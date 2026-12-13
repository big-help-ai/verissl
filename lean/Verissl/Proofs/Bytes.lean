import Verissl.Extracted.Funs
open Aeneas Aeneas.Std Result

/-!
# Byte-vector helpers

Specs for `src/bytes.rs`: appending a slice, or a prefix of one, to a `Vec<u8>`.
-/

namespace verissl.bytes

theorem take_succ {α} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]!] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem h]
  rfl

theorem append_prefix_loop.spec (v : alloc.vec.Vec U8) (s : Slice U8) (n j : Usize)
    (pre : List U8) (hn : n.val ≤ s.length) (hpre : pre.length + n.val ≤ Usize.max)
    (hj : j.val ≤ n.val) (hv : v.val = pre ++ s.val.take j.val) :
    append_prefix_loop v s n j ⦃ r => r.val = pre ++ s.val.take n.val ⦄ := by
  unfold append_prefix_loop
  split
  · step*
    · simp [hv] at *; scalar_tac
    · simp_all [take_succ s.val j.val (by scalar_tac)]
  · simp only [WP.spec_ok]
    rw [hv, show j.val = n.val by scalar_tac]
termination_by n.val - j.val
decreasing_by scalar_decr_tac

@[step] theorem append_prefix.spec (v : alloc.vec.Vec U8) (s : Slice U8) (n : Usize)
    (hn : n.val ≤ s.length) (hv : v.val.length + n.val ≤ Usize.max) :
    append_prefix v s n ⦃ r => r.val = v.val ++ s.val.take n.val ⦄ := by
  unfold append_prefix
  step with append_prefix_loop.spec (pre := v.val) as ⟨ r, hr ⟩
  all_goals first | exact hr | simp

@[step] theorem append.spec (v : alloc.vec.Vec U8) (s : Slice U8)
    (hv : v.val.length + s.length ≤ Usize.max) :
    append v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold append
  step with append_prefix.spec as ⟨ r, hr ⟩
  simp [hr]

end verissl.bytes
