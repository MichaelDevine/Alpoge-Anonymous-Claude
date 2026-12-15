import Proofs.SchemesCurves.AbelianVarietySchemesCurvesNs526

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.LinearRecurrenceNatNs.ConvexMeasureNs48

open NumberField Matrix Complex

def ArtinGaloisNs2692 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

end ExplicitBounds.LinearRecurrenceNatNs.ConvexMeasureNs48

end

namespace ExplicitBounds.LinearRecurrenceNatNs.LinearRecurrenceNatNs2

open NumberField Polynomial Module IntermediateField

theorem computable_eq_lem_936 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n := LinearRecurrenceNatNs10.computable_eq_lem_380.to_comp.comp hf hg

theorem computable_eq_lem_116 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n := Primrec.nat_add.to_comp.comp hf hg

theorem computable_eq_lem_174 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n := Primrec.nat_mul.to_comp.comp hf hg

end ExplicitBounds.LinearRecurrenceNatNs.LinearRecurrenceNatNs2

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.LinearRecurrenceNatNs.ConvexMeasureNs48

open NumberField Matrix Complex

def ArtinGaloisNs3084 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ

variable {f g : ℕ → ℕ}

theorem ArtinGaloisNs2692.artin_galois_eq_lem_7584 (h : ArtinGaloisNs2692 f) : ArtinGaloisNs3084 f := ⟨h.1, h.2.1⟩

theorem artin_galois_eq_lem_3798 (k : ℕ) : ArtinGaloisNs3084 fun _ => k :=
  ⟨.const _, monotone_const⟩

theorem artin_galois_eq_lem_4874 : ArtinGaloisNs3084 fun n => n := ⟨.id, monotone_id⟩

theorem ArtinGaloisNs3084.add (h : ArtinGaloisNs3084 f) (k : ArtinGaloisNs3084 g) :
    ArtinGaloisNs3084 fun n => f n + g n :=
    ⟨LinearRecurrenceNatNs2.computable_eq_lem_116 h.1 k.1, h.2.add k.2⟩

theorem ArtinGaloisNs3084.mul (h : ArtinGaloisNs3084 f) (k : ArtinGaloisNs3084 g) :
    ArtinGaloisNs3084 fun n => f n * g n :=
  ⟨LinearRecurrenceNatNs2.computable_eq_lem_174 h.1 k.1, fun _ _ e =>
    Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem ArtinGaloisNs3084.pow (h : ArtinGaloisNs3084 f) (k : ArtinGaloisNs3084 g) :
    ArtinGaloisNs3084 fun n => (f n + 1) ^ g n :=
  ⟨LinearRecurrenceNatNs2.computable_eq_lem_936 (LinearRecurrenceNatNs2.computable_eq_lem_116 h.1
    (.const 1)) k.1, fun _ _ e =>
    (Nat.pow_le_pow_left (Nat.succ_le_succ (h.2 e)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (k.2 e))⟩

end ExplicitBounds.LinearRecurrenceNatNs.ConvexMeasureNs48

end

namespace ExplicitBounds.LinearRecurrenceNatNs.ConvexMeasureNs48

open NumberField Matrix Complex

theorem artin_galois_exists_of_computable_lem_2 {Φ : ℕ → ℕ} (h : Computable Φ) :
    ∃ Ψ, ArtinGaloisNs2692 Ψ ∧ ∀ m n, m ≤ n → Φ m ≤ Ψ n := by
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

end ExplicitBounds.LinearRecurrenceNatNs.ConvexMeasureNs48
