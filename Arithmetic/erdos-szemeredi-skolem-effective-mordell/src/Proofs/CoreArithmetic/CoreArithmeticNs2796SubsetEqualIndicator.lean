import Proofs.CoreArithmetic.CoreArithmeticNs1650WittSubspaceEq
import Proofs.CoreArithmetic.CoreArithmeticNs2796CoreArithmeticNs1252

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M L : AlgClosureLoc10} [NumberField K] [NumberField M] [NumberField L] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ}
  {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)}
omit [NumberField K] [NumberField M]

theorem CoreArithmeticNs1276.subsetEqualIndicator (h : CoreArithmeticNs1276 A X π) (convexMeasureDef_642 : l ≠ 0) (k : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _, π (l • a) = 0) :
    CoreArithmeticNs1252 X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.finrankDef_12.sg, ⟨fun _ => witt_subspace_eq_lem_1474, by simp, convexMeasureDef_642, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem CoreArithmeticNs1276.mvpoly_poly_le_of_submodule_lem (h : CoreArithmeticNs1276 A X π) (convexMeasureDef_642 : l ≠ 0) (k : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _, π (l • a) = 0) {γ : CoreArithmeticNs92 K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : SchemesCurvesNs36.CoreArithmeticNs1034 A, (8 * l) • P = 0 → γ • P = P) :
    SchemesCurvesNs922 ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
