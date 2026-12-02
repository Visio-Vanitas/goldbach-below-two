import GoldbachBelowTwo.Upper170.RestUpper.Bridge
import GoldbachBelowTwo.Certificates.Pos170.Data01
import GoldbachBelowTwo.Certificates.Pos170.Data02
import GoldbachBelowTwo.Certificates.Pos170.Data03
import GoldbachBelowTwo.Certificates.Pos170.Data04
import GoldbachBelowTwo.Certificates.Pos170.Data05
import GoldbachBelowTwo.Certificates.Pos170.Data06
import GoldbachBelowTwo.Certificates.Pos170.Data07
import GoldbachBelowTwo.Certificates.Pos170.Data08
import GoldbachBelowTwo.Certificates.Pos170.Data09
import GoldbachBelowTwo.Certificates.Pos170.Data10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Upper170.RestUpper
open Pos170

theorem chunk01_valid : chunk01.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk01_len : chunk01.length = 800 := by decide +kernel
theorem chunk02_valid : chunk02.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk02_len : chunk02.length = 800 := by decide +kernel
theorem chunk03_valid : chunk03.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk03_len : chunk03.length = 800 := by decide +kernel
theorem chunk04_valid : chunk04.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk04_len : chunk04.length = 800 := by decide +kernel
theorem chunk05_valid : chunk05.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk05_len : chunk05.length = 800 := by decide +kernel
theorem chunk06_valid : chunk06.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk06_len : chunk06.length = 800 := by decide +kernel
theorem chunk07_valid : chunk07.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk07_len : chunk07.length = 800 := by decide +kernel
theorem chunk08_valid : chunk08.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk08_len : chunk08.length = 800 := by decide +kernel
theorem chunk09_valid : chunk09.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk09_len : chunk09.length = 800 := by decide +kernel
theorem chunk10_valid : chunk10.all (fun e => isValidPatK e.b) = true := by decide +kernel
theorem chunk10_len : chunk10.length = 800 := by decide +kernel

end GoldbachBelowTwo.Upper170.RestUpper
