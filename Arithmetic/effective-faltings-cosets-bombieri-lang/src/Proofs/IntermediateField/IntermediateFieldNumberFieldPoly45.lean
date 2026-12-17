import Proofs.Scheme.SchemeNumberFieldRingHom5

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace aux_sym_4781.AuxNs25.AuxNs203

open NumberField Matrix Complex

def AuxNs5870 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

end aux_sym_4781.AuxNs25.AuxNs203

end

namespace aux_sym_4781.AuxNs25.AuxNs1043

open NumberField Polynomial Module IntermediateField

theorem computable_lem_598 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n := AuxNs5323.computable_lem_229.to_comp.comp hf hg

theorem computable_lem_50 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n := Primrec.nat_add.to_comp.comp hf hg

theorem computable_lem_84 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n := Primrec.nat_mul.to_comp.comp hf hg

end aux_sym_4781.AuxNs25.AuxNs1043

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs25.AuxNs203

open NumberField Matrix Complex

def AuxNs6700 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ

variable {f g : ℕ → ℕ}

theorem AuxNs5870.aux_lem_24207 (h : AuxNs5870 f) : AuxNs6700 f := ⟨h.1, h.2.1⟩

theorem aux_lem_12354 (k : ℕ) : AuxNs6700 fun _ => k :=
  ⟨.const _, monotone_const⟩

theorem aux_lem_15777 : AuxNs6700 fun n => n := ⟨.id, monotone_id⟩

theorem AuxNs6700.add (h : AuxNs6700 f) (k : AuxNs6700 g) :
    AuxNs6700 fun n => f n + g n :=
    ⟨AuxNs1043.computable_lem_50 h.1 k.1, h.2.add k.2⟩

theorem AuxNs6700.mul (h : AuxNs6700 f) (k : AuxNs6700 g) :
    AuxNs6700 fun n => f n * g n :=
  ⟨AuxNs1043.computable_lem_84 h.1 k.1, fun _ _ e =>
    Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem AuxNs6700.pow (h : AuxNs6700 f) (k : AuxNs6700 g) :
    AuxNs6700 fun n => (f n + 1) ^ g n :=
  ⟨AuxNs1043.computable_lem_598 (AuxNs1043.computable_lem_50 h.1
    (.const 1)) k.1, fun _ _ e =>
    (Nat.pow_le_pow_left (Nat.succ_le_succ (h.2 e)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (k.2 e))⟩

end aux_sym_4781.AuxNs25.AuxNs203

end

namespace aux_sym_4781.AuxNs25.AuxNs203

open NumberField Matrix Complex

theorem le_of_computable_lem_7 {Φ : ℕ → ℕ} (h : Computable Φ) :
    ∃ Ψ, AuxNs5870 Ψ ∧ ∀ m n, m ≤ n → Φ m ≤ Ψ n := by
  let Ψ (n : ℕ) : ℕ := Nat.rec (Φ 0 + 1) (fun n x => x + Φ (n + 1) + 1) n
  have s (n) : Ψ (n + 1) = Ψ n + Φ (n + 1) + 1 := rfl
  have m : Monotone Ψ := monotone_nat_of_le_succ fun n => by rw [s]; omega
  refine ⟨Ψ, ⟨Computable.nat_rec .id (.const _) (h := fun _ x => x.2 + Φ (x.1 + 1) + 1)
    (show Computable fun y : ℕ × ℕ × ℕ => y.2.2 + Φ (y.2.1 + 1) + 1 by fun_prop), m, fun n => ?_⟩,
    fun a n e => le_trans ?_ (m e)⟩
  · induction n with
    | zero => exact Nat.succ_pos _
    | succ n ih => rw [s]; omega
  · cases a
    · exact Nat.le_succ _
    · rw [s]; omega

end aux_sym_4781.AuxNs25.AuxNs203
