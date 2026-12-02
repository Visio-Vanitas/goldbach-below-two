import GoldbachBelowTwo.Upper170.RestUpper.Bridge
import GoldbachBelowTwo.Certificates.Pos170.Data11
import GoldbachBelowTwo.Certificates.Pos170.Data12
import GoldbachBelowTwo.Certificates.Pos170.Data13
import GoldbachBelowTwo.Certificates.Pos170.Data14
import GoldbachBelowTwo.Certificates.Pos170.Data15
import GoldbachBelowTwo.Certificates.Pos170.Data16
import GoldbachBelowTwo.Certificates.Pos170.Data17
import GoldbachBelowTwo.Certificates.Pos170.Data18
import GoldbachBelowTwo.Certificates.Pos170.Data19
import GoldbachBelowTwo.Certificates.Pos170.Data20

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Upper170.RestUpper
open Pos170

theorem chunk11_valid : chunk11.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk11_len : chunk11.length = 800 := by decide +kernel
theorem chunk12_valid : chunk12.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk12_len : chunk12.length = 800 := by decide +kernel
theorem chunk13_valid : chunk13.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk13_len : chunk13.length = 800 := by decide +kernel
theorem chunk14_valid : chunk14.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk14_len : chunk14.length = 800 := by decide +kernel
theorem chunk15_valid : chunk15.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk15_len : chunk15.length = 800 := by decide +kernel
theorem chunk16_valid : chunk16.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk16_len : chunk16.length = 800 := by decide +kernel
theorem chunk17_valid : chunk17.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk17_len : chunk17.length = 800 := by decide +kernel
theorem chunk18_valid : chunk18.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk18_len : chunk18.length = 800 := by decide +kernel
theorem chunk19_valid : chunk19.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk19_len : chunk19.length = 800 := by decide +kernel
theorem chunk20_valid : chunk20.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk20_len : chunk20.length = 429 := by decide +kernel

end GoldbachBelowTwo.Upper170.RestUpper
