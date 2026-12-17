module
public import Proofs.Polynomial.PolyPrimeLog5

@[expose] public section

namespace AuxNs3019.AuxNs6292

private theorem computable_lem_48 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem log_le_lem_346 (n : ℕ) :
    Nat.findGreatest (fun k => 2 ^ k ≤ n) n = Nat.log 2 n := by
  rw [Nat.findGreatest_eq_iff]
  refine ⟨Nat.log_le_self 2 n, fun h => Nat.pow_log_le_self 2 ?_, fun k hk _ aux_sym_11025 => ?_⟩
  · rintro rfl
    simp at h
  · exact hk.not_ge (Nat.le_log_of_pow_le one_lt_two aux_sym_11025)

theorem log_computable_lem_3 : Primrec (Nat.log 2) :=
  (Primrec.nat_findGreatest (p := fun n k => 2 ^ k ≤ n) Primrec.id
    (Primrec.nat_le.comp (computable_lem_48.comp (Primrec.const 2) Primrec.snd) Primrec.fst)).of_eq
    log_le_lem_346

theorem computable_lem_237 : Primrec₂ auxDef_5670 :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (computable_lem_48.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
      (Primrec.succ.comp Primrec.fst))

theorem computable_lem_252 :
    Primrec fun t : ℕ × ℕ × ℕ => logDef_50 t.1 t.2.1 t.2.2 := by
  have hd : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hL : Primrec fun t : ℕ × ℕ × ℕ => auxDef_5670 t.2.1 t.2.2 :=
    computable_lem_237.comp hd (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp hL
      (Primrec.nat_mul.comp (Primrec.const 3) (computable_lem_48.comp (Primrec.const 256) hd)))
    (log_computable_lem_3.comp (computable_lem_48.comp (Primrec.nat_mul.comp
      (computable_lem_48.comp Primrec.fst (Primrec.const 2)) (computable_lem_48.comp hL (Primrec.const 9))) hd))

theorem computable_lem_466 : Primrec₂ logDef_35 := by
  have hk : Primrec fun t : ℕ × ℕ => 6 * (t.2 + 1) :=
    Primrec.nat_mul.comp (Primrec.const 6) (Primrec.succ.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 13)
      (Primrec.nat_mul.comp (Primrec.const 6) (log_computable_lem_3.comp Primrec.fst)))
    (computable_lem_48.comp (Primrec.nat_mul.comp (Primrec.const 8)
      (computable_lem_48.comp hk (Primrec.succ.comp (computable_lem_48.comp (Primrec.const 2) hk)))) hk)

theorem computable_lem_781 {K : ℕ → ℕ} (hK : Computable K) :
    Computable₂ fun e M : ℕ => logDef_50 (K (2 * e + 3)) (e + 2) M := by
  have he : Primrec fun t : ℕ × ℕ => 2 * t.1 + 3 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 3)
  have hd : Primrec fun t : ℕ × ℕ => t.1 + 2 :=
    Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  have ht : Computable fun t : ℕ × ℕ => (K (2 * t.1 + 3), t.1 + 2, t.2) :=
    (hK.comp he.to_comp).pair (hd.to_comp.pair Computable.snd)
  exact (computable_lem_252.to_comp.comp ht).of_eq fun _ => rfl

theorem computable_lem_516 (K : ℕ) : Computable (logDef_35 K) :=
  (computable_lem_466.comp (Primrec.const K) Primrec.id).to_comp

end AuxNs3019.AuxNs6292
