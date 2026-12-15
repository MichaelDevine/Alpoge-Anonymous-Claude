import Proofs.PolynomialRings.MPolynomialRingsEqPart3
import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.ArtinGalois.MatrixLinearNs618MatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs2068NcardSuppEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura Matrix

theorem core_arithmetic_eq_lem_14588 {F G : ℕ → ℕ} {S : WittSubspaceNs1120} (c2 : PureShimura.F.ArtinGaloisNs674) (artinGaloisDef_132 : IsPolynomialRingsEqPred1466 F S) (nm : combinatoricsGraphDef_78 F S) (hG : ∀ R, F R ≤ G R) : CombinatoricsGraphNs560 G S := by
  intro D c M R s l cm k σ h
  have core_arithmetic_le_lem_1308 : ConvexMeasureSitesNs 3 R := ⟨by norm_num, dvd_rfl, le_trans (by norm_num) s.1⟩
  have fix : ∀ a : ℂ, PolynomialRingsNs410 (F R) a → σ a = a := fun a ha => h a (combinatorics_graph_le_of_abs_lem_36 (hG R) (combinatorics_graph_le_of_abs_lem_20 ha))
  obtain ⟨u, m, IsCoreArithmeticLePred110⟩ := PureShimura.MatrixLinearNs832.MatrixLinearNs618.core_arithmetic_exists_lem_942 l.1 l.2.1 (fix _ (nm D (S.C D) R rfl s M l).ζ) cm.1
    fun i j => fix _ (artinGaloisDef_132 D M R c s l cm k i j)
  refine ⟨fix _ (nm D (S.C D) R rfl s 3 core_arithmetic_le_lem_1308).ζ, ⟨u, m⟩, fun u' m' => PureShimura.MatrixLinearNs806.core_arithmetic_dvd_lem_168 ?_ IsCoreArithmeticLePred110⟩
  obtain ⟨β, a, b, e⟩ := PureShimura.MatrixLinearNs832.MatrixLinearNs618.core_arithmetic_exists_lem_518 m m'
  simpa [PureShimura.MatrixLinearNs826.MatrixLinearNs2068.ncard_supp_eq_zero_of_lin_indep_lem c2 a cm.1 b.symm] using e M l.1

theorem core_arithmetic_eq_lem_20242 {F : ℕ → ℕ} {S : WittSubspaceNs1120} (c2 : PureShimura.F.ArtinGaloisNs674) (artinGaloisDef_132 : IsPolynomialRingsEqPred1466 F S) (nm : combinatoricsGraphDef_78 F S) : CombinatoricsGraphNs560 F S :=
  core_arithmetic_eq_lem_14588 c2 artinGaloisDef_132 nm fun _ => le_rfl

theorem core_arithmetic_eq_lem_11130 {F : ℕ → ℕ} {S : WittSubspaceNs1120} (g : PolynomialRingsNs712 F) (c2 : PureShimura.F.ArtinGaloisNs674) (artinGaloisDef_132 : IsPolynomialRingsEqPred1466 F S) (nm : combinatoricsGraphDef_78 F S) : CombinatoricsGraphNs560 (IsCombinatoricsGraphLePred60 F) S :=
  core_arithmetic_eq_lem_14588 c2 artinGaloisDef_132 nm fun R => g.IsMatrixLinearLePred76 1

end PureShimuraBounds.M
