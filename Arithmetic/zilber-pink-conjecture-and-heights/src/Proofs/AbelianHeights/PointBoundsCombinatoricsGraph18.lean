import Proofs.WittSubspace.PointBoundsMvpolyPolyInf
import Proofs.PolynomialRings.PolynomialRingsCharZeroNCharZeroDerivEqMvpoly

noncomputable section
namespace Arithmetic2.PointBounds
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open MvPolynomial NumberField AbcStatement Height Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsCharZeroNs
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 IsMatrixDerivSumEqZeroPred height_2)
variable {F : Type} [Field F]

private def combinatoricsGraphDef_18 {s g : ℕ} (E : Fin s → Fin (g + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (E i : ℕ)

private def mvpolyPolyDef_1330 (γ : Type) {σ : Type} {s : ℕ} (e : Fin s → σ) (g : ℕ) :
    MvPolynomial ((γ ⊕ (Fin s → Fin (g + 1))) ⊕ σ) ℤ :=
  ∑ E, X (Sum.inl (Sum.inr E)) * rename (Sum.inr ∘ e) (monomial (combinatoricsGraphDef_18 E) 1)

private theorem coeff_eq_of_mvpoly_poly_lem_352 {s g : ℕ} (P : MvPolynomial (Fin s) F) (hP : P.totalDegree ≤ g) :
    ∑ E : Fin s → Fin (g + 1), monomial (combinatoricsGraphDef_18 E) (P.coeff (combinatoricsGraphDef_18 E)) = P := by
  classical
  have hinj : Function.Injective (combinatoricsGraphDef_18 (s := s) (g := g)) := fun E E' h =>
    funext fun i => Fin.ext (by simpa [combinatoricsGraphDef_18] using DFunLike.congr_fun h i)
  rw [← Finset.sum_image (f := fun d => monomial d (P.coeff d)) fun E _ E' _ h => hinj h]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_).symm
  · have hd' : ∀ i, d i < g + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans ((le_totalDegree hd).trans hP))
    exact Finset.mem_image.2 ⟨fun i => ⟨d i, hd' i⟩, Finset.mem_univ _, by ext i; simp [combinatoricsGraphDef_18]⟩
  · simp [notMem_support_iff.1 hd]

private theorem coeff_eq_of_mvpoly_poly_lem_64 {γ σ : Type} {s g : ℕ} (c : γ → F) (e : Fin s → σ)
    (P : MvPolynomial (Fin s) F) (hP : P.totalDegree ≤ g) :
    subst (Sum.elim c fun E => P.coeff (combinatoricsGraphDef_18 E)) (mvpolyPolyDef_1330 γ e g) = rename e P := by
  conv_rhs => rw [← coeff_eq_of_mvpoly_poly_lem_352 P hP]
  simp only [subst, mvpolyPolyDef_1330, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [monomial_eq, Function.comp_def]

private theorem abelian_heights_eq_of_mvpoly_poly_lem_16 {α β R : Type} [CommRing R] {f : α → β} (hf : Function.Injective f)
    (ℓ : List α) (P : MvPolynomial α R) :
    rename f (mvpolyPolyDerivDef_20 ℓ P) = mvpolyPolyDerivDef_20 (ℓ.map f) (rename f P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [deriv_eq_of_mvpoly_poly_lem_148, List.map_cons, deriv_eq_of_mvpoly_poly_lem_148, ← ih, pderiv_rename hf]

private theorem tot_deg_le_lem_204 {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    (mvpolyPolyDef_1330 γ e g).totalDegree ≤ s * g + 1 := by
  refine totalDegree_finsetSum_le fun E _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, add_comm]
  refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)) 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, id (combinatoricsGraphDef_18 E i) ≤ ∑ _i : Fin s, g :=
        Finset.sum_le_sum fun i _ => by simpa [combinatoricsGraphDef_18] using Nat.lt_succ_iff.1 (E i).2
    _ = s * g := by simp

private theorem abelian_heights_le_lem_1004 {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    mvpolyPolySuppDef_64 (mvpolyPolyDef_1330 γ e g) ≤ (g + 1) ^ s := by
  calc _ ≤ ∑ h_step_hyp_63400 : Fin s → Fin (g + 1), 1 :=
        (sum_le_of_mvpoly_poly_lem_10 _ _).trans (Finset.sum_le_sum fun E _ => by
          rw [rename_monomial, X, monomial_mul_monomial, one_mul, mvpoly_poly_deriv_eq_lem_234])
    _ = (g + 1) ^ s := by simp

private theorem core_arithmetic_le_lem_1364 {a : ℕ} {G G' : ℕ → ℕ} (hG : CoreArithmeticNs24 a G G') (g : ℕ) : coreArithmeticDef_1626 a g ≤ G' g := by
  have ideal_mem_lem_130 : ∀ b, b ≤ G b := fun b =>
    ((by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)).trans (hG.1.2 b)
  have core_arithmetic_le_of_exp_norm_lem : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => by rw [Function.iterate_succ_apply]; exact (ideal_mem_lem_130 b).trans (ih _)
  calc coreArithmeticDef_1626 a g ≤ G g := hG.1.2 g
    _ ≤ G^[8] (G g) := core_arithmetic_le_of_exp_norm_lem 8 _
    _ = G^[9] g := (Function.iterate_succ_apply G 8 g).symm
    _ ≤ G' g := hG.2 g

private theorem abelian_heights_le_lem_1102 {a g s : ℕ} (hs : s ≤ a) :
    g + (g + 1) ^ s + (s * g + 1) * (g + 1) ≤ coreArithmeticDef_1626 a g := by
  show _ ≤ (a + g + 2) ^ (a + 10) ^ 2
  set m := a + g + 2 with hm
  have h1 : (g + 1) ^ s ≤ m ^ (a + 3) :=
    ((Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) hs)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (s * g + 1) * (g + 1) ≤ m ^ 3 := by
    have h : s * g + 1 ≤ m * m := by nlinarith
    calc (s * g + 1) * (g + 1) ≤ (m * m) * m := Nat.mul_le_mul h (by omega)
      _ = m ^ 3 := by ring
  have h3 : m ^ 3 ≤ m ^ (a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : g ≤ m ^ (a + 3) := (by omega : g ≤ m).trans (Nat.le_self_pow (by omega) m)
  calc _ ≤ 4 * m ^ (a + 3) := by omega
    _ ≤ m ^ 2 * m ^ (a + 3) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = m ^ (a + 5) := by ring
    _ ≤ m ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

private theorem log_height_le_lem_74 [NumberField F] (q : F) : 0 ≤ ht q :=
  div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)

private theorem abelian_heights_eq_of_mvpoly_poly_lem_74 {γ δ ι S : Type} [CommRing S] (c : γ → S) (d : δ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : abelianHeightsDef_36 (Sum.elim c d) x (rename (Sum.map Sum.inl id) P) = abelianHeightsDef_36 c x P := by
  simp only [abelianHeightsDef_36, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext k
  rcases k with k | k <;> rfl

private theorem abelian_heights_eq_of_mvpoly_poly_lem_54 {γ δ ι F : Type} [CommRing F] (c : γ → F) (d : δ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : subst (Sum.elim c d) (rename (Sum.map Sum.inl id) P) = subst c P := by
  simp only [subst, aeval_rename]
  congr 2
  funext k
  rcases k with k | k <;> rfl

private theorem deriv_eq_of_mvpoly_poly_lem_174 {γ δ ι : Type} (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv (Sum.inr l) (rename (Sum.map (Sum.inl : γ → γ ⊕ δ) id) P) =
      rename (Sum.map Sum.inl id) (pderiv (Sum.inr l) P) :=
  pderiv_rename (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩) (Sum.inr l) P

private theorem deriv_eq_of_mvpoly_poly_lem_76 {γ σ : Type} (c : γ → F) (t : σ → F) (l : σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (pderiv l (subst c P)) = abelianHeightsDef_36 c t (pderiv (Sum.inr l) P) := by
  show aeval t (pderiv l (aeval (Sum.elim (fun j => C (c j)) X) P)) = _
  rw [← mvpoly_poly_deriv_eq_lem_226, mvpoly_poly_eq_lem_1934, aeval_def, algebraMap_int_eq]
  rfl

private theorem sum_eq_lem_1168 {ι κ : Type} [Fintype ι] (w : ι → F) (u v : κ → F) (t : F) (f : ι → κ) :
    ∑ l, w l * (u - t • v) (f l) = ∑ l, w l * u (f l) - t * ∑ l, w l * v (f l) := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem abelian_heights_prop_of_matrix_inj_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 h_step_hyp_10992 : PolynomialRingsNs116 σ r}
    {c₀ : 𝓛.γ → F} {c' : h_step_hyp_10992.γ → F}
    {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    (h_le_hyp_8720 : ArtinGaloisNs1958 𝓛 c₀ x V A) (j₀ : Fin 𝓛.s) (index : Fin h_step_hyp_10992.s → Fin 𝓛.s) (h_inj_hyp_66 : Function.Injective index)
    (coeff_ne_zero_of_val_lem : ∀ k, index k ≠ j₀) (he : ∀ k, h_step_hyp_10992.e k = 𝓛.e (index k)) (hcover : ∀ k, k ≠ j₀ → ∃ k', index k' = k)
    (witt_subspace_eq_zero_lem_174 : ∀ i, abelianHeightsDef_36 c' x (h_step_hyp_10992.ρ i) = abelianHeightsDef_36 c₀ x (𝓛.ρ i))
    (h_step_hyp_21978 : (fun i => subst c' (h_step_hyp_10992.ρ i)) = fun i => subst c₀ (𝓛.ρ i))
    (htan : ∀ v, IsMatrixDerivSumEqZeroPred h_step_hyp_10992 c' x v ↔ IsMatrixDerivSumEqZeroPred 𝓛 c₀ x v)
    (h_step_hyp_29918 : IsMvpolyPolyPropPred238 (Finset.univ.map h_step_hyp_10992.e) (fun i => subst c' (h_step_hyp_10992.R i)) (x ∘ Sum.inl))
    (artin_galois_le_lem_3434 : ∀ i, i ≠ 𝓛.e j₀ → ∀ l, abelianHeightsDef_36 c' (x ∘ Sum.inl) (pderiv (Sum.inr l) (h_step_hyp_10992.R i)) =
      abelianHeightsDef_36 c₀ (x ∘ Sum.inl) (pderiv (Sum.inr l) (𝓛.R i))) :
    ∃ A', ArtinGaloisNs1958 h_step_hyp_10992 c' x V A' := by
  classical
  set L : (σ ⊕ Fin r → F) → F := fun v =>
    ∑ l, abelianHeightsDef_36 c' (x ∘ Sum.inl) (pderiv (Sum.inr l) (h_step_hyp_10992.R (𝓛.e j₀))) * v (Sum.inl l)
  have hout : ∀ i, i ∉ Finset.univ.map h_step_hyp_10992.e → i ≠ 𝓛.e j₀ → i ∉ Finset.univ.map 𝓛.e := by
    intro i hi hij hi'
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi'
    obtain ⟨k', rfl⟩ := hcover k fun h => hij (h ▸ rfl)
    exact hi (Finset.mem_map.2 ⟨k', Finset.mem_univ _, he k'⟩)
  have hL : L (A j₀) ≠ 0 := by
    intro h0
    have core_arithmetic_eq_lem_15176 := h_step_hyp_29918.2 (fun l => A j₀ (Sum.inl l)) (fun l hl => ?_) (fun i hi => ?_)
    · have h1 := congrFun core_arithmetic_eq_lem_15176 (𝓛.e j₀)
      simp [h_le_hyp_8720.submodule_exists_of_sum_prod_lem] at h1
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hl
      rw [he, h_le_hyp_8720.submodule_exists_of_sum_prod_lem]
      simp [Ne.symm (coeff_ne_zero_of_val_lem k)]
    · simp only [deriv_eq_of_mvpoly_poly_lem_76]
      by_cases hij : i = 𝓛.e j₀
      · subst hij
        rw [← h0]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · simp only [artin_galois_le_lem_3434 i hij]
        rw [← (h_le_hyp_8720.prop_fld_1704 j₀).2 i (hout i hi hij)]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨fun k => A (index k) - (L (A (index k)) / L (A j₀)) • A j₀,
    ⟨h_le_hyp_8720.ne_zero, fun i => (witt_subspace_eq_zero_lem_174 i).trans (h_le_hyp_8720.zero i), by rw [h_step_hyp_21978]; exact h_le_hyp_8720.prop_fld_1786, h_step_hyp_29918,
      h_le_hyp_8720.dual, fun i => (htan _).2 (h_le_hyp_8720.tangent i), fun i k => ?_, fun k => ⟨(htan _).2 fun i => ?_, fun i hi => ?_⟩⟩⟩
  · simp [he, h_le_hyp_8720.submodule_exists_of_sum_prod_lem, h_inj_hyp_66.eq_iff, (coeff_ne_zero_of_val_lem k).symm]
  · have h := sum_eq_lem_1168 (fun l => abelianHeightsDef_36 c₀ x (pderiv (Sum.inr l) (𝓛.ρ i))) (A (index k)) (A j₀)
      (L (A (index k)) / L (A j₀)) id
    simp only [id] at h
    rw [h, (h_le_hyp_8720.prop_fld_1704 _).1 i, (h_le_hyp_8720.prop_fld_1704 j₀).1 i, mul_zero, sub_zero]
  · by_cases hij : i = 𝓛.e j₀
    · subst hij
      rw [sum_eq_lem_1168]
      change L (A (index k)) - L (A (index k)) / L (A j₀) * L (A j₀) = 0
      rw [div_mul_cancel₀ _ hL, sub_self]
    · simp only [artin_galois_le_lem_3434 i hij]
      rw [sum_eq_lem_1168, (h_le_hyp_8720.prop_fld_1704 _).2 i (hout i hi hij), (h_le_hyp_8720.prop_fld_1704 j₀).2 i (hout i hi hij),
        mul_zero, sub_zero]

theorem abelian_heights_eq_lem_2396 : IsWittSubspaceEqPred542 := by
  intro cut a G G' hG F _ _ σ _ _ r g 𝓛 c₀ x V A h hσ hS h_le_hyp_8720 hrel
  classical
  obtain ⟨H, h_ne_zero_hyp_280, h_tot_deg_hyp_2, h_step_hyp_39580, h_step_hyp_24646⟩ := hrel
  have hN := core_arithmetic_le_lem_1364 hG g
  have hsa : 𝓛.s ≤ a := by
    have := Fintype.card_le_of_embedding 𝓛.e
    rw [Fintype.card_fin] at this
    exact this.trans hσ
  have log_height_finrank_log_le_lem_8 := abelian_heights_le_lem_1102 (g := g) hsa
  have h0 : 0 ≤ h := (log_height_le_lem_74 _).trans (h_step_hyp_39580 0)
  let toT : Fin 𝓛.s → Finset.univ.map 𝓛.e := fun i => ⟨𝓛.e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have h_inj_hyp_74 : Function.Injective toT := fun i i' hii => 𝓛.e.injective (congrArg Subtype.val hii)
  obtain ⟨ℓ, j, hℓ, h_eq_hyp_4572⟩ := cut σ F F (Finset.univ.map 𝓛.e) (fun i => subst c₀ (𝓛.R i)) (x ∘ Sum.inl)
    (rename toT H) h_le_hyp_8720.etale
    (by
      rw [Algebra.algebraMap_self, map_id]
      exact fun h' => h_ne_zero_hyp_280 (rename_injective _ h_inj_hyp_74 (by rw [h', map_zero])))
    (by rw [aeval_rename]; exact h_step_hyp_24646)
  obtain ⟨j₀, -, prop_fld_236⟩ := Finset.mem_map.1 j.2
  rw [← prop_fld_236] at h_eq_hyp_4572
  have hlen : ℓ.length ≤ g := hℓ.trans ((totalDegree_rename_le _ _).trans h_tot_deg_hyp_2)
  set J := (Finset.univ : Finset (Fin 𝓛.s)).erase j₀
  let index : Fin J.card → Fin 𝓛.s := fun k => (J.equivFin.symm k : Fin 𝓛.s)
  have h_inj_hyp_66 : Function.Injective index := fun k k' hk => J.equivFin.symm.injective (Subtype.ext hk)
  have coeff_ne_zero_of_val_lem : ∀ k, index k ≠ j₀ := fun k => (Finset.mem_erase.1 (J.equivFin.symm k).2).1
  have hcover : ∀ k, k ≠ j₀ → ∃ k', index k' = k := fun k hk =>
    ⟨J.equivFin ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩⟩, by simp [index]⟩
  let c' : 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)) → F := Sum.elim c₀ fun E => H.coeff (combinatoricsGraphDef_18 E)
  let D := mvpolyPolyDerivDef_20 ((ℓ.map Subtype.val).map Sum.inr) (mvpolyPolyDef_1330 𝓛.γ 𝓛.e g)
  let h_step_hyp_10992 : PolynomialRingsNs116 σ r :=
    { γ := 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))
      c := 0
      s := J.card
      e := ⟨fun k => 𝓛.e (index k), 𝓛.e.injective.comp h_inj_hyp_66⟩
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
      ρ := fun i => rename (Sum.map Sum.inl id) (𝓛.ρ i) }
  let c₁ : h_step_hyp_10992.γ → F := c'
  have mvpoly_poly_coeff_eq_lem_106 : Finset.univ.map h_step_hyp_10992.e = (Finset.univ.map 𝓛.e).erase (𝓛.e j₀) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨fun h' => coeff_ne_zero_of_val_lem k (𝓛.e.injective h'), index k, rfl⟩
    · rintro ⟨hy, k, rfl⟩
      obtain ⟨k', hk'⟩ := hcover k fun h' => hy (h' ▸ rfl)
      exact ⟨k', show 𝓛.e (index k') = 𝓛.e k by rw [hk']⟩
  have hR : (fun i => subst c₁ (h_step_hyp_10992.R i)) = Function.update (fun i => subst c₀ (𝓛.R i)) (𝓛.e j₀)
      (rename Subtype.val (List.foldr (fun i P => pderiv i P) (rename toT H) ℓ)) := by
    funext i
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D (𝓛.e j₀)) = _
      rw [Function.update_self]
      show aeval (Sum.elim (fun k => C (c' k)) X) (mvpolyPolyDerivDef_20 ((ℓ.map Subtype.val).map Sum.inr)
        (mvpolyPolyDef_1330 𝓛.γ 𝓛.e g)) = rename Subtype.val (mvpolyPolyDerivDef_20 ℓ (rename toT H))
      rw [mvpoly_poly_eq_lem_520, abelian_heights_eq_of_mvpoly_poly_lem_16 Subtype.val_injective, rename_rename]
      exact congrArg _ (coeff_eq_of_mvpoly_poly_lem_64 c₀ 𝓛.e H h_tot_deg_hyp_2)
    · rw [Function.update_of_ne hi]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i) = _
      rw [Function.update_of_ne hi, abelian_heights_eq_of_mvpoly_poly_lem_54]
  have witt_subspace_eq_zero_lem_174 : ∀ i, abelianHeightsDef_36 c₁ x (h_step_hyp_10992.ρ i) = abelianHeightsDef_36 c₀ x (𝓛.ρ i) := fun i => by
    show abelianHeightsDef_36 c' x (rename (Sum.map Sum.inl id) (𝓛.ρ i)) = _
    simp only [c', abelian_heights_eq_of_mvpoly_poly_lem_74]
  have h_step_hyp_21978 : (fun i => subst c₁ (h_step_hyp_10992.ρ i)) = fun i => subst c₀ (𝓛.ρ i) :=
    funext fun i => by
      show subst c' (rename (Sum.map Sum.inl id) (𝓛.ρ i)) = _
      simp only [c', abelian_heights_eq_of_mvpoly_poly_lem_54]
  have htan : ∀ v, IsMatrixDerivSumEqZeroPred h_step_hyp_10992 c₁ x v ↔ IsMatrixDerivSumEqZeroPred 𝓛 c₀ x v := fun v => by
    unfold IsMatrixDerivSumEqZeroPred
    refine forall_congr' fun i => ?_
    show ∑ l, abelianHeightsDef_36 c' x (pderiv (Sum.inr l) (rename (Sum.map Sum.inl id) (𝓛.ρ i))) * v l = 0 ↔ _
    simp only [c', deriv_eq_of_mvpoly_poly_lem_174, abelian_heights_eq_of_mvpoly_poly_lem_74]
  have h_step_hyp_29918 : IsMvpolyPolyPropPred238 (Finset.univ.map h_step_hyp_10992.e) (fun i => subst c₁ (h_step_hyp_10992.R i)) (x ∘ Sum.inl) := by
    rw [mvpoly_poly_coeff_eq_lem_106, hR]; exact h_eq_hyp_4572
  have artin_galois_le_lem_3434 : ∀ i, i ≠ 𝓛.e j₀ → ∀ l, abelianHeightsDef_36 c₁ (x ∘ Sum.inl) (pderiv (Sum.inr l) (h_step_hyp_10992.R i)) =
      abelianHeightsDef_36 c₀ (x ∘ Sum.inl) (pderiv (Sum.inr l) (𝓛.R i)) := fun i hi l => by
    show abelianHeightsDef_36 c' _ (pderiv _ (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)) = _
    rw [Function.update_of_ne hi, deriv_eq_of_mvpoly_poly_lem_174, abelian_heights_eq_of_mvpoly_poly_lem_74]
  obtain ⟨A', hA'⟩ := abelian_heights_prop_of_matrix_inj_lem_2 (h_step_hyp_10992 := h_step_hyp_10992) h_le_hyp_8720 j₀ index h_inj_hyp_66 coeff_ne_zero_of_val_lem (fun k => rfl) hcover witt_subspace_eq_zero_lem_174 h_step_hyp_21978 htan h_step_hyp_29918 artin_galois_le_lem_3434
  have hB : Bounded2 ((g + 1) ^ 𝓛.s + (𝓛.s * g + 1)) (mvpolyPolyDef_1330 𝓛.γ 𝓛.e g) :=
    ⟨(tot_deg_le_lem_204 _).trans (Nat.le_add_left _ _),
      (abelian_heights_le_lem_1004 _).trans ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))⟩
  have hinj : Function.Injective (Sum.map (Sum.inl : 𝓛.γ → 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) (id : σ → σ)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  have h_inj_hyp_128 : Function.Injective (Sum.map (Sum.inl : 𝓛.γ → 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)))
      (id : σ ⊕ Fin r → σ ⊕ Fin r)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  have h_le_hyp_7400 : g ≤ G' g := by omega
  refine ⟨h_step_hyp_10992, c₁, A', ⟨?_, fun i => ?_, fun i => ?_⟩, hA', ?_, ?_, fun i f hf => ?_⟩
  · show card (𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) ≤ G' g
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have := hS.1
    omega
  · show Bounded2 (G' g) (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_1002 hB (tot_deg_le_lem_204 _) _)
      simp only [List.length_map]
      have : (𝓛.s * g + 1) + (𝓛.s * g + 1) * ℓ.length ≤ (𝓛.s * g + 1) * (g + 1) :=
        calc _ = (𝓛.s * g + 1) * (ℓ.length + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Function.update_of_ne hi]
      exact (polynomial_rings_iff_of_mvpoly_poly_lem_74 hinj).2 (witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_7400 (hS.2.1 i))
  · exact (polynomial_rings_iff_of_mvpoly_poly_lem_74 h_inj_hyp_128).2 (witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_7400 (hS.2.2 i))
  · show J.card < 𝓛.s
    have := Finset.card_erase_lt_of_mem (Finset.mem_univ j₀)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  · show 1 + ∑ k, ht (c' k) ≤ 1 + ∑ k, ht (c₀ k) + G' g * h
    rw [Fintype.sum_sum_type]
    simp only [c', Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ E : Fin 𝓛.s → Fin (g + 1), ht (H.coeff (combinatoricsGraphDef_18 E)) ≤ ((g + 1) ^ 𝓛.s : ℕ) * h := by
      refine (Finset.sum_le_sum fun E _ => h_step_hyp_39580 _).trans ?_
      simp
    have h2 : (((g + 1) ^ 𝓛.s : ℕ) : ℝ) * h ≤ G' g * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (g + 1) ^ 𝓛.s ≤ G' g)) h0
    linarith
  · show rename (Sum.map Sum.inl id) (𝓛.ρ i) = _
    rw [hf, rename_rename]
    rfl

end Arithmetic2.PointBounds
