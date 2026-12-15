module
public import Proofs.MatrixLinear.MatrixLinearNs2080IdealMemMvpoly
public import Proofs.ArtinGalois.MatrixLinearNs2080CombinationSumMem2000
public import Proofs.ArtinGalois.MatrixLinearNs1786MvpolyPolyExists
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace MatrixLinearNs1786
open MatrixLinearNs2080

theorem submodule_sum_iff_lem_8 {E : Type} [Field E] {g m : ℕ} (e : Fin m → Fin g → E) :
    ∃ (p : ℕ) (lam : Fin p → Fin g → E), ∀ (L : Type) [Field L] [Algebra E L] (t : Fin g → L),
      (∀ i, ∑ a, lam i a • t a = 0) ↔ t ∈ Submodule.span L (Set.range fun j a => algebraMap E L (e j a)) := by
  classical
  obtain ⟨m', e', σ, matrix_linear_eq_zero_lem_1192, -, h_mem_hyp_2074⟩ := MatrixLinearNs1930.submodule_exists_lem_8 (Submodule.span E (Set.range e))
  refine ⟨g, fun i a => (if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0, fun L _ _ t => ?_⟩
  have matrix_linear_eq_lem_5150 : ∀ (t : Fin g → L) (i : Fin g),
      ∑ a, ((if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0) • t a =
        t i - ∑ s, e' s i • t (σ s) := by
    intro t i
    simp only [sub_smul, Finset.sum_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have key : t = ∑ s, t (σ s) • fun a => algebraMap E L (e' s a) := by
      funext i
      have hi := ht i
      rw [matrix_linear_eq_lem_5150, sub_eq_zero] at hi
      rw [hi, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
    rw [key]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (ideal_mem_of_mvpoly_poly_lem_50 (matrix_linear_eq_zero_lem_1192 s))
  · intro i
    rw [matrix_linear_eq_lem_5150]
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hj := congrFun (h_mem_hyp_2074 (e j) (Submodule.subset_span ⟨j, rfl⟩)) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      show algebraMap E L (e j i) - ∑ s, e' s i • algebraMap E L (e j (σ s)) = 0
      rw [sub_eq_zero, hj, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, Algebra.smul_def, mul_comm]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      rw [add_sub_add_comm, hx, hy, add_zero]
    | smul c x _ hx =>
      have hc : ∀ s, e' s i • (c • x) (σ s) = c * (e' s i • x (σ s)) := fun s => by
        rw [Pi.smul_apply, smul_eq_mul, mul_smul_comm]
      simp only [hc, ← Finset.mul_sum]
      rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, hx, mul_zero]

theorem matrix_linear_mem_of_mvpoly_poly_lem_234 (hIS : MatrixLinearNs2324) {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous2 ρ) (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508)
    (E : Type) [Field E] [Algebra k E] (Γ : AddSubgroup (G.CoreArithmeticNs62 E)) (hΓ : Γ.FG) :
    ∃ T : Finset E, ∀ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) →
      ∀ γ ∈ Γ, ∀ x, PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74 γ x → IntegralAt ω.Λ O x := by
  classical
  obtain ⟨T₀, hT₀⟩ := hIS k r ι ρ hρ ω G
  obtain ⟨S, hS⟩ := hΓ
  have hch : ∀ P : G.CoreArithmeticNs62 E, ∃ (o : Fin (r + 1)) (x : Fin (r + 1) → E), ω.IsAbelianHeightsEqZeroPred8 o x ∧ PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74 P x :=
    fun P => PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ (P : ω.CoreArithmeticNs62 E)
  choose core_arithmetic_eq_lem_3926 wittSubspaceDef_1026 hxc using hch
  refine ⟨T₀.image (algebraMap k E) ∪ S.biUnion fun P => Finset.univ.image (wittSubspaceDef_1026 P), fun O hO γ hγ x hx => ?_⟩
  obtain ⟨H, hH⟩ := hT₀ E O fun t ht => hO _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
  have hle : Γ ≤ H := by
    rw [← hS, AddSubgroup.closure_le]
    intro P hP
    refine (hH P (wittSubspaceDef_1026 P) (hxc P).2).2 ⟨core_arithmetic_eq_lem_3926 P, (hxc P).1.1, by rw [(hxc P).1.2.1]; exact one_ne_zero, fun l => ?_⟩
    rw [(hxc P).1.2.1, div_one]
    exact hO _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩))
  exact (hH γ x hx).1 (hle hγ)

end MatrixLinearNs1786

open ArtinGaloisLinearNs MatrixLinearNs2080 MatrixLinearNs1786

theorem matrix_linear_eq_lem_8784 : MatrixLinearNs1786 := by
  intro hCK h_subset_hyp_46 hSI hIS hFG h_eq_hyp_3928 k _ _ r ι ρ hρ ω G hSp h_step_hyp_9172 _ E K _ _ _ _ _ _ _ o ξ h hξ Γ hΓ hd
  classical
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨m, e, he⟩, C, hN, h_step_hyp_22746⟩ := hCK k r ι ρ hρ ω hSp h_step_hyp_9172 E K o ξ h hξ
  have hN' : ∀ D : Derivation E K K, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have matrix_linear_eq_zero_lem_1192 : ∀ t, (∃ D, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D ∧ artinGaloisDef_1012 ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := he
  obtain ⟨p, lam, val_fld_4140⟩ := submodule_sum_iff_lem_8 e
  have h_norm_lt_hyp_92 : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
      ∃ D, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D ∧ artinGaloisDef_1012 ω o ξ D = t :=
    fun t ht => (matrix_linear_eq_zero_lem_1192 t).2 ((val_fld_4140 K t).1 ht)
  by_cases core_arithmetic_eq_lem_7230 : ∀ D' : Derivation E C C, D' = 0
  · have h_step_hyp_14332 : ∀ D : Derivation E K K, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D := fun D => (hN' D).2 fun f hf => by
      obtain ⟨c, hc⟩ := matrix_linear_eq_lem_11204 (C := C)
        (MatrixLinearNs1930.matrix_linear_prop_lem_2136 (K := C) (x := ⟨f, hf⟩) fun D' => by rw [core_arithmetic_eq_lem_7230 D']; rfl)
      have hfc : f = algebraMap E K c := by
        rw [IsScalarTower.algebraMap_apply E C K, hc]
        rfl
      rw [hfc, D.map_algebraMap]
    refine ⟨m, e, fun t => ?_⟩
    rw [← matrix_linear_eq_zero_lem_1192 t]
    exact ⟨fun ⟨D, _, hD⟩ => ⟨D, h_step_hyp_14332 D, hD⟩, fun ⟨D, _, hD⟩ => ⟨D, trivial, hD⟩⟩
  · push_neg at core_arithmetic_eq_lem_7230
    obtain ⟨D', hD'⟩ := core_arithmetic_eq_lem_7230
    have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
      intro f hf
      refine ⟨⟨f, h_step_hyp_22746 f fun D hD => ?_⟩, rfl⟩
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (C := C) D fun c => (hN' D).1 hD _ c.2
      rw [← core_arithmetic_eq_lem_15176]
      exact hf v
    have h_submodule_eq_hyp_12 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value_2 a o ξ v = 0 := by
      intro v i
      have h_card_hyp_180 : MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) (v.restrictScalars E) :=
        (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
      exact (val_fld_4140 K _).2 ((matrix_linear_eq_zero_lem_1192 _).1 ⟨_, h_card_hyp_180, rfl⟩) i
    have h_step_hyp_2904 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e) := by
      intro t ht
      have h1 := (val_fld_4140 E t).1 fun i => by simpa [smul_eq_mul] using ht i
      simpa using h1
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ j, ∃ v : Derivation C K K, ∀ a, ω.value_2 a o ξ v = algebraMap E K (e j a) := by
      intro j
      obtain ⟨D, hD, h_step_hyp_47186⟩ := (matrix_linear_eq_zero_lem_1192 _).2 (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (C := C) D fun c => (hN' D).1 hD _ c.2
      refine ⟨v, fun a => ?_⟩
      rw [show (⇑v : K → K) = ⇑D from funext core_arithmetic_eq_lem_15176]
      exact (artin_galois_eq_lem_5058 ω o ξ D a).symm.trans (congrFun h_step_hyp_47186 a)
    obtain ⟨N, n, o', y, hy, hcov⟩ := h_subset_hyp_46 k r ι ρ hρ ω G hSp h_step_hyp_9172 E C K o ξ h hξ hmax m p e lam h_step_hyp_2904 h_submodule_eq_hyp_12 matrix_linear_eq_of_mvpoly_poly_lem_12
    obtain ⟨j₀, -⟩ := hcov ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, h.1, by rw [h.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
    set w : Derivation E C C → Fin p → C :=
      fun D i => (n j₀ : C)⁻¹ * ∑ a, lam i a • ω.value_2 a (o' j₀) (y j₀) D
    have hrel : ∀ (D : Derivation E K K) (D' : Derivation E C C),
        (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (w D' i) = 1 • ∑ a, lam i a • ω.value_2 a o ξ D := by
      intro D D' hD i
      have h1 := (hy j₀).2.2 D D' hD i
      have core_arithmetic_le_lem_1142 : (n j₀ : K) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
      show algebraMap C K ((n j₀ : C)⁻¹ * ∑ a, lam i a • ω.value_2 a (o' j₀) (y j₀) D') = _
      rw [map_mul, map_inv₀, map_natCast, h1, one_smul, nsmul_eq_mul, inv_mul_cancel_left₀ core_arithmetic_le_lem_1142]
    have h_step_hyp_32670 : ∀ j (D' : Derivation E C C) i,
        ∑ a, lam i a • ω.value_2 a (o' j) (y j) D' = n j • w D' i := by
      intro j D' i
      apply (algebraMap C K).injective
      obtain ⟨D, hD⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (K := K) D'
      rw [(hy j).2.2 D D' hD i, map_nsmul, hrel D D' hD i, one_smul]
    obtain ⟨F, h_diff_hyp_104, h_mem_hyp_4018⟩ := hFG k r ι ρ hρ ω G E Γ hΓ
    obtain ⟨F', h_step_hyp_43890, -, h_step_hyp_2324⟩ := convex_measure_eq_of_measurable_lem_46 ξ hξ (fun j l => algebraMap C K (y j l)) F h_diff_hyp_104
    obtain ⟨T₁, hT₁⟩ := matrix_linear_mem_of_mvpoly_poly_lem_234 hIS hρ ω G E Γ hΓ
    obtain ⟨T₂, hT₂⟩ := hSI r N ω.Λ E K (coreArithmeticDef_2378 ξ fun j l => algebraMap C K (y j l)) fun O hO hint => hcov O hO hint
    obtain ⟨q, hq, h_step_hyp_57614⟩ := h_eq_hyp_3928 k r ι ρ hρ ω E C N p n o' (fun i => y i.1 i.2) lam w
      (fun j => ⟨(hy j).1, (hy j).2.1, h_step_hyp_32670 j⟩) ⟨D', hD'⟩
      (fun _ h0 => artin_galois_eq_zero_lem_100 (w' := w) hN' h_norm_lt_hyp_92 one_pos hrel hSp h hξ h0)
      (fun _ hs => artin_galois_eq_zero_lem_578 (w' := w) hN' h_norm_lt_hyp_92 one_pos hrel hSp h_step_hyp_9172 h hξ hs) F' h_step_hyp_43890 (T₁ ∪ T₂)
    have h_eq_hyp_9790 : ∀ q₁ : MvPolynomial (Fin N × Fin (r + 1)) E,
        aeval (coreArithmeticDef_2378 ξ fun j l => algebraMap C K (y j l)) (rename (fun i => (some i.1, i.2)) q₁) =
          algebraMap C K (aeval (fun i => y i.1 i.2) q₁) := by
      intro q₁
      rw [aeval_rename, ← aeval_algebraMap_apply]
      rfl
    obtain ⟨q₀, hq₀, hx₀⟩ := h_step_hyp_2324 (rename (fun i => (some i.1, i.2)) q) (by
      rw [h_eq_hyp_9790]
      exact (map_ne_zero _).2 hq)
    obtain ⟨γ, hγ, x, hx, hxq, h_mem_hyp_1888⟩ := hd q₀ hq₀
    have hxo : x o = 1 := by
      have h1 := h_mem_hyp_1888 (X o - 1) (by simp [h.2.1])
      simpa [sub_eq_zero] using h1
    obtain ⟨x', h_step_hyp_16784, h_sum_eq_hyp_46, h_step_hyp_7388, h_step_hyp_36780, h_mem_hyp_3724⟩ := hx₀ x (fun l => h_mem_hyp_4018 γ hγ x o hx hxo l) hxq h_mem_hyp_1888
    obtain ⟨O, h_prod_mem_hyp_44, hnot⟩ := h_step_hyp_57614 (fun i => x' (some i.1, i.2)) (fun i => h_sum_eq_hyp_46 _)
      (fun q₁ hq₁ => by
        have h1 := h_step_hyp_7388 (rename (fun i => (some i.1, i.2)) q₁) (by rw [h_eq_hyp_9790, hq₁, map_zero])
        rw [aeval_rename] at h1
        exact h1)
      (by
        rw [aeval_rename] at h_mem_hyp_3724
        exact h_mem_hyp_3724)
    have hint : IntegralAt ω.Λ O x := hT₁ O (fun t ht => h_prod_mem_hyp_44 t (Finset.mem_union_left _ ht)) γ hγ x hx
    have hint' : IntegralAt ω.Λ O fun l => x' (none, l) := by
      have h1 : (fun l => x' (none, l)) = x := funext h_step_hyp_16784
      rw [h1]
      exact hint
    obtain ⟨j, hj⟩ := hT₂ x' h_step_hyp_7388 h_step_hyp_36780 O (fun t ht => h_prod_mem_hyp_44 t (Finset.mem_union_right _ ht)) hint'
    exact (hnot j hj).elim

end Corollaries.LogCotangent
