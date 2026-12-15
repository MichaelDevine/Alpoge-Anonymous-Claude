import Proofs.CoreArithmetic.SchemesCurvesNs36CoreArithmeticEq
import Proofs.SchemesCurves.CoreArithmeticNs2796NormLePred22
import Proofs.CoreArithmetic.CoreArithmeticNs2796CoreArithmeticNs1252

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M L : AlgClosureLoc10} [NumberField K] [NumberField M] [NumberField L] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ}
  {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)}

theorem core_arithmetic_iff_of_ncard_abs_lem {G C : Type} [Group G] [AddCommGroup C] (w : G →* AddMonoid.End C) {N c : ℕ}
    (f : {y : C | N • y = 0}.Finite) (h : {y : C | N • y = 0}.ncard ≤ c) : ∃ H : Subgroup G,
      H.Normal ∧ H.index ≠ 0 ∧ H.index ≤ c.factorial ∧ ∀ γ, γ ∈ H ↔ ∀ y, N • y = 0 → w γ y = y := by
  let S := {y : C | N • y = 0}
  have := f.fintype
  let a : G →* Function.End S :=
    { toFun γ y := ⟨w γ y, show N • _ = 0 by rw [← map_nsmul, show N • y.1 = 0 from y.2, map_zero]⟩
      map_one' := funext fun y => Subtype.ext (DFunLike.congr_fun w.map_one y.1)
      map_mul' γ δ := funext fun y => Subtype.ext (DFunLike.congr_fun (w.map_mul γ δ) y.1) }
  have k := Subgroup.index_ker a.toHomPerm
  refine ⟨a.toHomPerm.ker, inferInstance, k ▸ Nat.card_pos.ne', k ▸ (Subgroup.card_le_card_group _).trans
    (Nat.card_perm.trans_le (Nat.factorial_le h)), fun γ => ⟨fun q y o =>
      (congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.1 q) (⟨y, o⟩ : S)) :), fun q => Equiv.ext fun y =>
        Subtype.ext (q _ y.2)⟩⟩

theorem core_arithmetic_eq_lem_17086 {A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} {m : ℕ}
    (h : ∀ (w : SchemesCurvesGaloisNs4.ArtinGaloisNs2550 K) (E : SchemesCurvesGaloisNs4.CoreArithmeticNs40 w), m < E.p → SchemesCurvesGaloisNs4.ArtinGaloisNs3078 A w) :
    SchemesCurvesNs752 (fun (γ : CoreArithmeticNs92 K) (P : SchemesCurvesNs36.CoreArithmeticNs1034 (IsNormLePred22 A)) => γ • P) m := by
  intro p _ i γ lt f N y n z
  let E : CoreArithmeticNs40 (ArtinGaloisNs2322.prime_eventually_lem (i.comp (algebraMap K AlgebraicNumbers))) := ⟨p, i, fun _ => Iff.rfl⟩
  exact h _ ⟨p, i, E.above⟩ lt γ ⟨⟨p, i, E.above⟩, f⟩ N y
    (fun c => n (Int.natCast_dvd_natCast.1 ((E.val_iff_lem_74 N).1 c))) z

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
