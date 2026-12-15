module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618StableArtinGalois2694
public import Proofs.ArtinGalois.CombinatoricsGraphNs618NormIdealPrimeMem
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PadicMatrixEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

variable (p : CoreArithmeticNs226 L) {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (val_fld_6550 : ArtinGaloisStableNs (h.A.pl p.1.P).T h.ω p.1.P p.1.prime_eventually_lem u f)

def artinGaloisDef_266 {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : val_fld_6550.T'.Sub κ :=
  val_fld_6550.IsIdealPrimeIffPred4 ((h.A.IsPolynomialRingsExistsPred102 p.1.P (h.e κ S)) ⊓ u κ)

theorem artin_galois_eq_lem_4726 {ε : ℕ → 𝓞 L} (hε : IsIdealMemPred8 p.1.P ε) (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    val_fld_6550.J κ (h.artinGaloisDef_266 p val_fld_6550 S) = h.A.IsPolynomialRingsExistsPred102 p.1.P (h.e κ S) ⊓ u κ :=
  val_fld_6550.artin_galois_eq_lem_2880 (artin_galois_prop_lem_2694 (h.artin_galois_prop_of_prime_lem_58 _ S) (witt_subspace_prop_of_prime_lem_80 _ _ (h.matrix_eq_of_prime_lem_10 _) hε hu).2)

theorem artin_galois_mem_lem_246 {ε : ℕ → 𝓞 L} (hε : IsIdealMemPred8 p.1.P ε) (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) : h.artinGaloisDef_266 p val_fld_6550 S ∈ val_fld_6550.T'.C κ := by
  rw [val_fld_6550.core_arithmetic_eq_zero_lem_1004, h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu S]
  refine ⟨((h.A.pl p.1.P).T.C (κ × h.D)).inf_mem (h.A.prop_fld_224 _ _).1.1 (hu κ).1, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine ((h.A.pl p.1.P).T.convex_measure_eq_zero_lem_766 ?_).symm
  calc h.A.IsPolynomialRingsExistsPred102 p.1.P (h.e κ S) ⊓ u κ ≤ u κ := inf_le_right
    _ = (h.A.pl p.1.P).T.tensorPower 0 (u κ) := (Closed2.convex_measure_mem_lem_46 (T := (h.A.pl p.1.P).T) (hu κ).1).symm
    _ ≤ (h.A.pl p.1.P).T.tensorPower (-φ) (u κ) := Closed2.convex_measure_le_lem_3892 (T := (h.A.pl p.1.P).T) (by linarith) (hu κ).1

theorem artin_galois_eq_of_ideal_prime_lem_8 (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    val_fld_6550.J κ (h.artinGaloisDef_266 p val_fld_6550 S) = h.A.IsPolynomialRingsExistsPred102 p.1.P (h.e κ S) ⊓ u κ := by
  classical
  exact h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu S

theorem mono_prop_of_ideal_prime_lem (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] : Monotone (h.artinGaloisDef_266 p val_fld_6550 (κ := κ)) := by
  classical
  intro S S' h_step_hyp_31768
  apply (val_fld_6550.J κ).le_iff_le.1
  rw [h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu, h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu]
  exact inf_le_inf_right _ ((h.A.IsPolynomialRingsExistsPred102 _).monotone (OrderHomClass.mono _ h_step_hyp_31768))

theorem artin_galois_prop_of_ideal_prime_lem_18 (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    val_fld_6550.T'.ConvexMeasureNs26 (h.artinGaloisDef_266 p val_fld_6550 S) ∧ val_fld_6550.T'.artinGaloisDef_56 (h.artinGaloisDef_266 p val_fld_6550 S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  classical
  have hT : (h.A.pl p.1.P).T.MatrixLinearNs p.1.P := h.matrix_eq_of_prime_lem_10 p.1.P
  have hm := h.artin_galois_mem_lem_246 p val_fld_6550 hε hu S
  have mvpoly_poly_ideal_exists_lem_42 : (h.A.pl p.1.P).T.ConvexMeasureNs26 (u κ) := (witt_subspace_prop_of_prime_lem_80 (h.A.pl p.1.P).T h.ω hT hε hu).1
  have hB := (h.A.prop_fld_224 p.1.P (h.e κ S)).1
  have h_ne_zero_hyp_2002 : (h.A.pl p.1.P).T.ConvexMeasureNs26 (h.A.IsPolynomialRingsExistsPred102 p.1.P (h.e κ S) ⊓ u κ) := hB.convex_measure_prop_lem_8 mvpoly_poly_ideal_exists_lem_42
  have hY : val_fld_6550.T'.ConvexMeasureNs26 (h.artinGaloisDef_266 p val_fld_6550 S) := by
    refine ⟨hm, ?_, fun r hr => ?_⟩
    · apply (val_fld_6550.J κ).le_iff_le.1
      rw [h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu, val_fld_6550.prop_fld_88]
      exact inf_le_right
    · apply (val_fld_6550.J κ).injective
      rw [val_fld_6550.artin_galois_eq_lem_3382, val_fld_6550.combinatorics_graph_mem_lem_310 r _ hm, val_fld_6550.combinatorics_graph_mem_lem_310 r _ (Closed2.convex_measure_le_lem_3976 (T := val_fld_6550.T') (ι := κ)), val_fld_6550.prop_fld_88,
        h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu, ← mvpoly_poly_ideal_exists_lem_42.2.2 r hr, ← inf_assoc, inf_right_idem, h_ne_zero_hyp_2002.2.2 r hr]
  refine ⟨hY, ?_⟩
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hcard
    have hsub : Subsingleton (𝓞 L ⧸ p.1.prime_eventually_lem) := (Nat.card_eq_one_iff_unique.1 hcard).1
    have h1 : (1 : 𝓞 L) ∈ p.1.prime_eventually_lem := (Ideal.Quotient.subsingleton_iff.1 hsub) ▸ Submodule.mem_top
    change (1 : 𝓞 L) ∈ RingHom.ker p.1.ι at h1
    exact one_ne_zero ((map_one p.1.ι).symm.trans (RingHom.mem_ker.1 h1))
  have hlg : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 S := by
    have := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (bot_le : (⊥ : h.W.M.Sub κ) ≤ S)
    rwa [ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at this
  have hrel := val_fld_6550.prop_fld_1316 (h.artinGaloisDef_266 p val_fld_6550 S) (val_fld_6550.T'.tensorPower 1 (val_fld_6550.T'.o.pow κ))
  rw [h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu, val_fld_6550.combinatorics_graph_mem_lem_310 1 _ (Closed2.convex_measure_le_lem_3976 (T := val_fld_6550.T') (ι := κ)), val_fld_6550.prop_fld_88,
    ArtinGaloisNormNs.artin_galois_prop_of_ideal_prime_lem_22 h p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard S,
    ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast] at hrel
  have core_arithmetic_eq_zero_lem_46 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf
  have hY' := (ENNReal.mul_right_inj core_arithmetic_eq_zero_lem_46 (ENNReal.natCast_ne_top f)).1 hrel
  show (val_fld_6550.T'.rel (h.artinGaloisDef_266 p val_fld_6550 S) (val_fld_6550.T'.tensorPower 1 (val_fld_6550.T'.o.pow κ))).toReal = ConvexMeasureNs826.matrixLinearDef_900 S
  rw [← hY', ENNReal.toReal_ofReal hlg]

theorem artin_galois_prop_of_ideal_matrix_lem_4 (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ)
    (S' : h.W.M.Sub κ') :
    h.artinGaloisDef_266 p val_fld_6550 (S ⊓ S'.tensorLiouvilleDef_10 (toF t)) =
      h.artinGaloisDef_266 p val_fld_6550 S ⊓ val_fld_6550.iso κ (((val_fld_6550.iso κ').symm (h.artinGaloisDef_266 p val_fld_6550 S')).tensorLiouvilleDef_10 t) := by
  classical
  apply (val_fld_6550.J κ).injective
  rw [val_fld_6550.artin_galois_eq_lem_3382, val_fld_6550.matrix_fld_6, h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu, h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu, h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu,
    map_inf, h.artin_galois_eq_of_matrix_lem_6, h.A.core_arithmetic_eq_of_matrix_prime_lem_12]
  unfold matrixDef_162
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_32]
  have huc : u κ ≤ (u κ').tensorLiouvilleDef_10 (matrixDef_8 h.ω t) :=
    CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (witt_subspace_le_of_matrix_prime_lem_4 _ _ (h.matrix_eq_of_prime_lem_10 _) hε hu t)
  exact le_antisymm
    (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans huc)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))

theorem artin_galois_prop_of_ideal_prime_lem_4 (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.artinGaloisDef_266 p val_fld_6550 (S.convex_measure_eq_lem_4092 S' : h.W.M.Sub (κ ⊕ κ')) = (h.artinGaloisDef_266 p val_fld_6550 S).convex_measure_eq_lem_4092 (h.artinGaloisDef_266 p val_fld_6550 S') := by
  classical
  have htop : h.artinGaloisDef_266 p val_fld_6550 (⊤ : h.W.M.Sub (κ ⊕ κ')) = val_fld_6550.T'.o.pow (κ ⊕ κ') := by
    apply (val_fld_6550.J _).injective
    rw [h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu, val_fld_6550.prop_fld_88, map_top, h.A.core_arithmetic_eq_lem_14748]
    exact inf_eq_right.2 (witt_subspace_prop_of_prime_lem_80 (h.A.pl p.1.P).T h.ω (h.matrix_eq_of_prime_lem_10 p.1.P) hε hu).1.2.1
  have hsplit : (S.convex_measure_eq_lem_4092 S' : h.W.M.Sub (κ ⊕ κ')) =
      ⊤ ⊓ S.tensorLiouvilleDef_10 (toF (IsCoreArithmeticExistsPred526 (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) ⊓
        S'.tensorLiouvilleDef_10 (toF (IsCoreArithmeticExistsPred526 (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) := by
    rw [top_inf_eq, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, toF, toF, submodule_iff_lem_204, submodule_iff_lem_204]
  have hc1 : val_fld_6550.iso (κ ⊕ κ') (((val_fld_6550.iso κ).symm (h.artinGaloisDef_266 p val_fld_6550 S)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) =
      (h.artinGaloisDef_266 p val_fld_6550 S).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ (Sum.inl : κ → κ ⊕ κ')) := by
    rw [← submodule_iff_lem_204 (Int.castRingHom (𝓞 L)), ← toCoreArithmeticNs16, val_fld_6550.matrix_fld_22, OrderIso.apply_symm_apply]
  have norm_le_lem_26 : val_fld_6550.iso (κ ⊕ κ') (((val_fld_6550.iso κ').symm (h.artinGaloisDef_266 p val_fld_6550 S')).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) =
      (h.artinGaloisDef_266 p val_fld_6550 S').tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ (Sum.inr : κ' → κ ⊕ κ')) := by
    rw [← submodule_iff_lem_204 (Int.castRingHom (𝓞 L)), ← toCoreArithmeticNs16, val_fld_6550.matrix_fld_22, OrderIso.apply_symm_apply]
  have hpo := ((h.artin_galois_prop_of_ideal_prime_lem_18 p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard S).1.convex_measure_eq_lem_4092
    (h.artin_galois_prop_of_ideal_prime_lem_18 p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard S').1).1
  rw [hsplit, h.artin_galois_prop_of_ideal_matrix_lem_4 p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard, h.artin_galois_prop_of_ideal_matrix_lem_4 p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard,
    htop, hc1, norm_le_lem_26, inf_assoc, ← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700]
  exact inf_eq_right.2 hpo.2.1

theorem artin_galois_prop_of_ideal_matrix_lem_10 (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    val_fld_6550.iso κ' (((val_fld_6550.iso κ).symm (h.artinGaloisDef_266 p val_fld_6550 S)).map t) ≤ h.artinGaloisDef_266 p val_fld_6550 (S.map (toF t)) := by
  classical
  apply (val_fld_6550.J κ').le_iff_le.1
  rw [val_fld_6550.matrix_fld_8, h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu, h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu, h.artin_galois_eq_of_matrix_lem_72]
  unfold matrixMatrixDef_244
  exact le_inf ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_left).trans (h.A.convex_measure_eq_of_matrix_lem_88 _ _ _))
    ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right).trans (witt_subspace_le_of_matrix_prime_lem_4 _ _ (h.matrix_eq_of_prime_lem_10 _) hε hu t))

theorem artin_galois_prop_of_ideal_prime_lem_8 (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) (a : val_fld_6550.T'.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16))
    (ha : ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ], ∀ S ∈ val_fld_6550.T'.C κ, val_fld_6550.J κ (a.app g S) = (h.A.polynomial_rings_eq_of_mvpoly_poly_lem_238 p.1.P).app g (val_fld_6550.J κ S))
    (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    a.app g (h.artinGaloisDef_266 p val_fld_6550 S) = h.artinGaloisDef_266 p val_fld_6550 ((h.W.act.hom g).app κ S) := by
  classical
  have hm := h.artin_galois_mem_lem_246 p val_fld_6550 hε hu S
  apply (val_fld_6550.J κ).injective
  rw [ha g _ hm, h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu, h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu,
    (h.A.polynomial_rings_eq_of_mvpoly_poly_lem_238 p.1.P).convex_measure_prop_lem_8 g (h.A.prop_fld_224 _ _).1.1 (hu κ).1, h.A.prop_fld_916, ← h.complex_analytic_mem_lem_154,
    witt_subspace_eq_of_prime_lem_48 _ _ (h.matrix_eq_of_prime_lem_10 _) hε hu]

theorem artin_galois_eq_of_ideal_prime_lem_14 (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) (U U' : h.W.M.Sub Unit) (hU : U ∈ h.W.IsAbsExistsPred4) (hU' : U' ∈ h.W.IsAbsExistsPred4) :
    h.artinGaloisDef_266 p val_fld_6550 (U ⊔ U') = h.artinGaloisDef_266 p val_fld_6550 U ⊔ h.artinGaloisDef_266 p val_fld_6550 U' := by
  classical
  apply (val_fld_6550.J Unit).injective
  rw [val_fld_6550.artin_galois_eq_lem_2328, h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu, h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu, h.artin_galois_eq_lem_4726 p val_fld_6550 hε hu, map_sup,
    h.artin_galois_eq_of_prime_lem_126 p.1.P hU hU']
  exact matrix_linear_le_lem_2066 _ _ (h.matrix_eq_of_prime_lem_10 _) hε hu hu' _ _ (h.A.prop_fld_224 _ _).1.1 (h.artin_galois_prop_of_prime_lem_58 _ _)
    (h.A.prop_fld_224 _ _).1.2.1 (h.A.prop_fld_224 _ _).1.1 (h.artin_galois_prop_of_prime_lem_58 _ _) (h.A.prop_fld_224 _ _).1.2.1

def IsPrimeZmodLtPred4 (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) : TensorLiouvilleNs6 L (𝓞 L) h.W.M p.1.P p.1.prime_eventually_lem where
  inj := IsFractionRing.injective (𝓞 L) L
  convex_measure_eq_lem_1214 := h.W.mass
  T := val_fld_6550.T'
  val_fld_5954 := val_fld_6550.val_fld_5954
  iso := val_fld_6550.iso
  prop_fld_112 := val_fld_6550.prop_fld_112
  iso_map := val_fld_6550.iso_map
  matrix_fld_22 := val_fld_6550.matrix_fld_22
  prop_fld_232 := val_fld_6550.prop_fld_232
  prop_fld_2064 := val_fld_6550.prop_fld_2064
  prop_fld_2102 := val_fld_6550.prop_fld_2102
  matrix_linear_mem_of_submodule_lem_156 := val_fld_6550.matrix_linear_mem_of_submodule_lem_156
  prop_fld_140 := val_fld_6550.prop_fld_140
  prop_fld_2112 := val_fld_6550.prop_fld_2112
  val := val_fld_6550.val
  matrix_linear_prop_lem_254 := val_fld_6550.matrix_linear_prop_lem_254
  val_fld_5942 := val_fld_6550.val_fld_5942
  scalar := val_fld_6550.scalar
  IsPolynomialRingsExistsPred102 {κ} _ := ⟨h.artinGaloisDef_266 p val_fld_6550, h.mono_prop_of_ideal_prime_lem p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard⟩
  prop_fld_224 S := h.artin_galois_prop_of_ideal_prime_lem_18 p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard S
  prop_fld_1888 S S' := h.artin_galois_prop_of_ideal_prime_lem_4 p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard S S'
  core_arithmetic_eq_of_matrix_prime_lem_12 t S S' := h.artin_galois_prop_of_ideal_matrix_lem_4 p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard t S S'
  convex_measure_eq_of_matrix_lem_88 t S := h.artin_galois_prop_of_ideal_matrix_lem_10 p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard t S

end Ext

end AnalyticZeroFree.Field
