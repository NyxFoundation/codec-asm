// Test-only snappy block-format oracle; all inputs come from tracked fixtures.
package main

import (
	"bufio"
	"encoding/hex"
	"fmt"
	"os"
	"strings"

	"github.com/golang/snappy"
)

func main() {
	in := bufio.NewScanner(os.Stdin)
	in.Buffer(make([]byte, 4*1024*1024), 4*1024*1024)
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	for in.Scan() {
		line := strings.TrimSpace(in.Text())
		if line == "" {
			continue
		}
		parts := strings.SplitN(line, " ", 2)
		op := parts[0]
		raw := ""
		if len(parts) > 1 {
			raw = parts[1]
		}
		data, err := hex.DecodeString(raw)
		if err != nil {
			fmt.Fprintf(out, "%s hex %v\n", op, err)
			continue
		}
		switch op {
		case "enc":
			fmt.Fprintf(out, "enc %x\n", snappy.Encode(nil, data))
		case "dec":
			if decoded, err := snappy.Decode(nil, data); err != nil {
				fmt.Fprintf(out, "dec err %v\n", err)
			} else {
				fmt.Fprintf(out, "dec %x\n", decoded)
			}
		default:
			fmt.Fprintf(out, "%s unknown-op\n", op)
		}
	}
}
