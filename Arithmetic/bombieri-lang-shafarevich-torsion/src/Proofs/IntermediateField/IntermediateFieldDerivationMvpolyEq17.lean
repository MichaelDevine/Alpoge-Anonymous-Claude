module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly58

@[expose] public section


noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open Fintype (card)

namespace AuxNs5744

theorem sum_eq_lem_245 {K : Type} [Field K] [CharZero K] {ι : Type} (u : Finset ι) (g : ι → K)
    (δ : ι → Derivation ℚ K K) (x : K) : (∑ i ∈ u, g i • δ i) x = ∑ i ∈ u, g i * δ i x := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem derivation_alg_hom_lem_2 (aux_sym_6266 : AuxNs5957.intermediateFieldDerivationDef_9) (aux_sym_9549 : AuxNs5957.intermediateFieldDerivationDef_13)
    {Ω L : Type} [Field Ω] [CharZero Ω] [Field L] [CharZero L] [Algebra Ω L] {ι : Type} (T : ι → L)
    (hT : AlgebraicIndependent Ω T) (κ : IntermediateField ℚ Ω) (hfg : κ.FG) (D : Derivation ℚ κ κ) :
    ∃ D' : Derivation ℚ L L, (∀ x : κ, D' (algebraMap κ L x) = algebraMap κ L (D x)) ∧ ∀ j, D' (T j) = 0 := by
  classical
  have : Algebra.EssFiniteType ℚ κ := IntermediateField.essFiniteType_iff.2 hfg
  obtain ⟨B, hB⟩ := exists_finset_isTranscendenceBasis ℚ κ
  have h_step_53904 : AlgebraicIndependent κ T := hT.restrictScalars (algebraMap κ Ω).injective
  have hind : AlgebraicIndependent ℚ (Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ))) :=
    hB.1.sumElim_comp h_step_53904
  set f := Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ)) with hf
  have hfinj : Function.Injective f := hind.injective
  obtain ⟨U, hU, h_step_35108⟩ := exists_isTranscendenceBasis_superset hind.to_subtype_range
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ L) (Subtype.val : U → L) :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 h_step_35108
  obtain ⟨δ, -, hδ⟩ := aux_sym_6266 L ⊥ U Subtype.val hbot
  have hfU : ∀ a, f a ∈ U := fun a => hU ⟨a, rfl⟩
  let D' : Derivation ℚ L L := ∑ b : B, algebraMap κ L (D b) • δ ⟨f (Sum.inr b), hfU _⟩
  have hD' : ∀ a, D' (f a) = ∑ b : B, algebraMap κ L (D b) * if Sum.inr b = a then 1 else 0 := by
    intro a
    simp only [D', sum_eq_lem_245]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show f a = ((⟨f a, hfU a⟩ : U) : L) from rfl, hδ]
    congr 1
    exact if_congr (by rw [Subtype.mk.injEq, hfinj.eq_iff]) rfl rfl
  have hκ : ∀ b : B, D' (algebraMap κ L b) = algebraMap κ L (D b) := by
    intro b
    simpa [hf] using hD' (Sum.inr b)
  refine ⟨D', ?_, fun j => by simpa [hf] using hD' (Sum.inl j)⟩
  let d₁ : Derivation ℚ κ L := Derivation.mk' (D'.toLinearMap ∘ₗ (IsScalarTower.toAlgHom ℚ κ L).toLinearMap)
    (fun a b => by simp [Algebra.smul_def, Derivation.leibniz])
  let d₂ : Derivation ℚ κ L := (Algebra.linearMap κ L).compDer D
  have aux_sym_6647 : d₁ - d₂ = 0 := by
    refine aux_sym_9549 κ ⊥ L B Subtype.val ((Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 hB) _ (fun x hx => ?_)
      (fun b => ?_)
    · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · simpa [d₁, d₂, sub_eq_zero] using hκ b
  intro x
  simpa [d₁, d₂, sub_eq_zero] using congrArg (fun d : Derivation ℚ κ L => d x) aux_sym_6647

end AuxNs5744

namespace AuxNs5744

theorem aeval_eq_of_derivation_lem_3 {L ι : Type} [Field L] [CharZero L] [Fintype ι] [DecidableEq ι] (d : Derivation ℚ L L)
    (x : ι → L) (q : MvPolynomial ι ℤ) : d (aeval x q) = ∑ l, aeval x (pderiv l q) * d (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

theorem of_derivation_mvpoly_lem_8 (h_step_44231 : AuxNs4123) {γ σ L : Type} [Fintype γ] [Fintype σ] [DecidableEq σ]
    [Field L] [CharZero L] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (c : γ → L) (t : Fin s → L) (ϑ : L) (z : γ → L) (d : Derivation ℚ L L) (hc : ∀ k, d (c k) = z k)
    (ht : ∀ j, d (t j) = 0) (hreg : 𝒮.AuxNs315 c t ϑ) (hρ : ∀ i, aeval (𝒮.aux_sym_271 c t ϑ) (ρ i) = 0) :
    𝒮.mvpolyAevalSumDef_11 ρ c t ϑ z := by
  obtain ⟨hW, hW', hx⟩ := hreg
  have aux_sym_4717 : Sum.elim (d.restrictScalars ℤ ∘ c) (d.restrictScalars ℤ ∘ t) = Sum.elim z 0 := by
    funext k
    cases k with
    | inl k => simp [hc]
    | inr j => simp [ht]
  have hs : ∀ f, d (mvpolyPolyEvalDef_14 c t ϑ f) = 𝒮.AuxNs336 c t ϑ (Sum.elim z 0) f := fun f => by
    simpa [aux_sym_4717] using h_step_44231 γ σ L s r 𝒮 (d.restrictScalars ℤ) c t ϑ f hW hW'
  have h_step_40667 : ∀ l, d (𝒮.aux_sym_271 c t ϑ l) = 𝒮.aux_sym_271 c t ϑ l * 𝒮.auxDef_7086 c t ϑ (Sum.elim z 0) l := by
    intro l
    obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (hx l)
    simp only [AuxNs1544.aux_sym_271, AuxNs1544.auxDef_7086, Derivation.leibniz_div, hs, smul_eq_mul]
    field_simp
  intro i
  have h := congrArg d (hρ i)
  rw [aeval_eq_of_derivation_lem_3, map_zero] at h
  simpa [h_step_40667] using h

end AuxNs5744

namespace AuxNs5744
variable {Ω : Type} [Field Ω] {s : ℕ}

def aux_sym_9076 {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S) :
    Polynomial (MvPolynomial (Fin s) Ω) →+* S :=
  Polynomial.eval₂RingHom (aeval t).toRingHom ϑ

variable (Ω s) in
abbrev auxDef_2325 : Type 1 := ∀ (S : Type) [Field S] [Algebra Ω S], (Fin s → S) → S → S

def AuxNs6044 (u : Polynomial (MvPolynomial (Fin s) Ω)) (e : auxDef_2325 Ω s) : Prop :=
  ∃ (n : ℕ) (p : Polynomial (MvPolynomial (Fin s) Ω)), ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    aux_sym_9076 t ϑ u ≠ 0 → aux_sym_9076 t ϑ u ^ n * e S t ϑ = aux_sym_9076 t ϑ p

namespace AuxNs6044
variable {u : Polynomial (MvPolynomial (Fin s) Ω)} {e e' : auxDef_2325 Ω s}

theorem aux_sym_9076 (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    AuxNs6044 u fun _ _ _ t ϑ => AuxNs5744.aux_sym_9076 t ϑ p :=
  ⟨0, p, fun _ _ _ _ _ _ => by simp⟩

theorem congr (h : AuxNs6044 u e) (h' : ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    AuxNs5744.aux_sym_9076 t ϑ u ≠ 0 → e' S t ϑ = e S t ϑ) : AuxNs6044 u e' := by
  obtain ⟨n, p, hp⟩ := h
  exact ⟨n, p, fun S _ _ t ϑ hu => by rw [h' S t ϑ hu, hp S t ϑ hu]⟩

theorem aux_lem_279 (a : ℤ) : AuxNs6044 u fun S _ _ _ _ => (a : S) :=
  (AuxNs6044.aux_sym_9076 (a : Polynomial (MvPolynomial (Fin s) Ω))).congr fun S _ _ t ϑ _ => by simp

theorem add (h : AuxNs6044 u e) (h' : AuxNs6044 u e') : AuxNs6044 u fun S _ _ t ϑ => e S t ϑ + e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' + p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem aux_sym_60 (h : AuxNs6044 u e) (h' : AuxNs6044 u e') : AuxNs6044 u fun S _ _ t ϑ => e S t ϑ - e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' - p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem mul (h : AuxNs6044 u e) (h' : AuxNs6044 u e') : AuxNs6044 u fun S _ _ t ϑ => e S t ϑ * e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * p', fun S _ _ t ϑ hu => ?_⟩
  rw [map_mul, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem aux_decl_448 (h : AuxNs6044 u e) (v : Polynomial (MvPolynomial (Fin s) Ω)) (hvu : v ∣ u) :
    AuxNs6044 u fun S _ _ t ϑ => e S t ϑ / AuxNs5744.aux_sym_9076 t ϑ v := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨w, hu⟩ := hvu
  refine ⟨n + 1, p * w, fun S _ _ t ϑ hu' => ?_⟩
  have aux_sym_6589 : AuxNs5744.aux_sym_9076 t ϑ v ≠ 0 := by
    rw [hu, map_mul] at hu'
    exact left_ne_zero_of_mul hu'
  rw [map_mul, ← hp S t ϑ hu', hu, map_mul]
  field_simp
  ring

theorem aux_sym_39 {ι : Type} (F : Finset ι) (e : ι → auxDef_2325 Ω s) (h : ∀ i, AuxNs6044 u (e i)) :
    AuxNs6044 u fun S _ _ t ϑ => ∑ i ∈ F, e i S t ϑ := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using aux_lem_279 (u := u) 0
  | insert a F ha ih => simpa [Finset.sum_insert ha] using (h a).add ih

theorem aeval {ι : Type} (q : MvPolynomial ι ℤ) (x : ι → auxDef_2325 Ω s) (h : ∀ l, AuxNs6044 u (x l)) :
    AuxNs6044 u fun S _ _ t ϑ => MvPolynomial.aeval (fun l => x l S t ϑ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using aux_lem_279 (u := u) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (h l)

end AuxNs6044
end AuxNs5744

namespace AuxNs5744
variable {γ σ Ω : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] {s r : ℕ}

def mvpolyDef_154 (c : γ → Ω) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) Ω :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
theorem alg_hom_eq_of_mvpoly_poly_lem_3 (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aux_sym_9076 t ϑ (h.map (mvpolyDef_154 c)) = mvpolyPolyEvalDef_14 (algebraMap Ω S ∘ c) t ϑ h := by
  simp only [aux_sym_9076, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, mvpolyPolyEvalDef_14]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a => by simp) (fun k => ?_)
  cases k <;> simp [mvpolyDef_154, aux_sym_636]

def aux_decl_360 (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → Ω) : Polynomial (MvPolynomial (Fin s) Ω) :=
  (Polynomial.derivative 𝒮.W).map (mvpolyDef_154 c) * ∏ l, ((𝒮.A l).map (mvpolyDef_154 c) * 𝒮.B.map (mvpolyDef_154 c))

omit [Fintype γ] [DecidableEq σ] in
theorem aux_iff_lem_851 (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S)
    (ϑ : S) : 𝒮.AuxNs315 (algebraMap Ω S ∘ c) t ϑ ↔
      aux_sym_9076 t ϑ (𝒮.W.map (mvpolyDef_154 c)) = 0 ∧ aux_sym_9076 t ϑ (aux_decl_360 𝒮 c) ≠ 0 := by
  simp [AuxNs1544.AuxNs315, AuxNs1544.aux_sym_271, aux_decl_360, alg_hom_eq_of_mvpoly_poly_lem_3, Finset.prod_ne_zero_iff]

def aux_sym_10816 (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω) (i : Fin r) :
    auxDef_2325 Ω s := fun S _ _ t ϑ => ∑ l, MvPolynomial.aeval (𝒮.aux_sym_271 (algebraMap Ω S ∘ c) t ϑ) (pderiv l (ρ i)) *
      (𝒮.aux_sym_271 (algebraMap Ω S ∘ c) t ϑ l * 𝒮.auxDef_7086 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l)

omit [Fintype γ] [DecidableEq σ] in
theorem alg_hom_of_mvpoly_poly_lem (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → Ω) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    AuxNs6044 (aux_decl_360 𝒮 c) fun S _ _ t ϑ => mvpolyPolyEvalDef_14 (algebraMap Ω S ∘ c) t ϑ h :=
  (AuxNs6044.aux_sym_9076 (h.map (mvpolyDef_154 c))).congr fun _ _ _ t ϑ _ => (alg_hom_eq_of_mvpoly_poly_lem_3 c t ϑ h).symm

omit [Fintype γ] [DecidableEq σ] in
theorem aux_lem_19048 (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    (𝒮.A l).map (mvpolyDef_154 c) ∣ aux_decl_360 𝒮 c ∧ 𝒮.B.map (mvpolyDef_154 c) ∣ aux_decl_360 𝒮 c := by
  have h := Finset.dvd_prod_of_mem (fun l => (𝒮.A l).map (mvpolyDef_154 c) * 𝒮.B.map (mvpolyDef_154 c))
    (Finset.mem_univ l)
  exact ⟨((dvd_mul_right _ _).trans h).trans (dvd_mul_left _ _),
    ((dvd_mul_left _ _).trans h).trans (dvd_mul_left _ _)⟩

omit [Fintype γ] [DecidableEq σ] in
theorem alg_hom_lem_117 (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    AuxNs6044 (aux_decl_360 𝒮 c) fun S _ _ t ϑ => 𝒮.aux_sym_271 (algebraMap Ω S ∘ c) t ϑ l :=
  ((alg_hom_of_mvpoly_poly_lem 𝒮 c (𝒮.A l)).aux_decl_448 _ (aux_lem_19048 𝒮 c l).2).congr fun _ _ _ t ϑ _ => by
    rw [alg_hom_eq_of_mvpoly_poly_lem_3]; rfl

omit [DecidableEq σ] in
theorem alg_hom_of_mvpoly_poly_lem_2 (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c z : γ → Ω) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    AuxNs6044 (aux_decl_360 𝒮 c) fun S _ _ t ϑ =>
      𝒮.AuxNs336 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) f := by
  have hz : ∀ k : γ ⊕ Fin s, AuxNs6044 (aux_decl_360 𝒮 c) fun S _ _ _ _ => Sum.elim (algebraMap Ω S ∘ z) 0 k := fun k =>
    (AuxNs6044.aux_sym_9076 (Polynomial.C (MvPolynomial.C (Sum.elim z 0 k)))).congr fun _ _ _ t ϑ _ => by
      cases k <;> simp [aux_sym_9076]
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), AuxNs6044 (aux_decl_360 𝒮 c) fun S _ _ t ϑ =>
      ∑ k : γ ⊕ Fin s, Sum.elim (algebraMap Ω S ∘ z) 0 k *
        mvpolyPolyEvalDef_14 (algebraMap Ω S ∘ c) t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b)) := fun h =>
    AuxNs6044.aux_sym_39 _ _ fun k => (hz k).mul (alg_hom_of_mvpoly_poly_lem 𝒮 c _)
  have hW' := (dvd_mul_right ((Polynomial.derivative 𝒮.W).map (mvpolyDef_154 c)) _ : _ ∣ aux_decl_360 𝒮 c)
  refine ((hd f).aux_sym_60 (((alg_hom_of_mvpoly_poly_lem 𝒮 c (Polynomial.derivative f)).mul (hd 𝒮.W)).aux_decl_448 _ hW')).congr
    fun _ _ _ t ϑ _ => ?_
  simp only [AuxNs1544.AuxNs336, alg_hom_eq_of_mvpoly_poly_lem_3]

omit [DecidableEq σ] in
theorem alg_hom_lem_220 (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c z : γ → Ω) (l : σ ⊕ Fin r) :
    AuxNs6044 (aux_decl_360 𝒮 c) fun S _ _ t ϑ =>
      𝒮.auxDef_7086 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l :=
  (((alg_hom_of_mvpoly_poly_lem_2 𝒮 c z (𝒮.A l)).aux_decl_448 _ (aux_lem_19048 𝒮 c l).1).aux_sym_60
    ((alg_hom_of_mvpoly_poly_lem_2 𝒮 c z 𝒮.B).aux_decl_448 _ (aux_lem_19048 𝒮 c l).2)).congr fun _ _ _ t ϑ _ => by
      simp only [AuxNs1544.auxDef_7086, alg_hom_eq_of_mvpoly_poly_lem_3]

omit [DecidableEq σ] in
theorem of_mvpoly_lem_181 (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω)
    (i : Fin r) : AuxNs6044 (aux_decl_360 𝒮 c) (aux_sym_10816 𝒮 ρ c z i) :=
  AuxNs6044.aux_sym_39 _ _ fun l => (AuxNs6044.aeval _ _ (alg_hom_lem_117 𝒮 c)).mul
    ((alg_hom_lem_117 𝒮 c l).mul (alg_hom_lem_220 𝒮 c z l))

end AuxNs5744

namespace AuxNs5744

theorem mvpoly_poly_eq_of_localization_lem {Ω : Type} [Field Ω] {s : ℕ} (ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
    (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    aux_sym_9076 (fun j => algebraMap (MvPolynomial (Fin s) Ω) _ (X j)) ϑ p = Polynomial.aeval ϑ p := by
  rw [Polynomial.aeval_def, aux_sym_9076, Polynomial.coe_eval₂RingHom]
  congr 1
  exact congrArg AlgHom.toRingHom
    (MvPolynomial.aeval_unique (IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) _)).symm

theorem mvpoly_localization_lem_8 (Ω : Type) [Field Ω] (s : ℕ) : AlgebraicIndependent Ω
    fun j : Fin s => algebraMap (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
      (X j) := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) Ω)
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) Ω) (FractionRing (MvPolynomial (Fin s) Ω)), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) Ω))
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))).injective.comp (IsFractionRing.injective _ _)
  exact (MvPolynomial.algebraicIndependent_X (Fin s) Ω).map'
    (f := IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))))
    hinj

end AuxNs5744

open AuxNs5744 in
theorem aux_lem_10479 : auxDef_8552 := by
  intro aux_sym_6266 aux_sym_9549 h_step_44231 hroots γ σ Ω _ _ _ _ _ _ s r 𝒮 ρ e c κ hc D hfg hvalid S' _ _ t ϑ hreg i
  let z : γ → Ω := fun k => (D ⟨c k, hc k⟩ : Ω)
  obtain ⟨n, p, hp⟩ := of_mvpoly_lem_181 𝒮 ρ c z i
  let L := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))
  let T : Fin s → L := fun j => algebraMap (MvPolynomial (Fin s) Ω) L (X j)
  obtain ⟨d, h_step_46578, h_step_53920⟩ := derivation_alg_hom_lem_2 aux_sym_6266 aux_sym_9549 T (mvpoly_localization_lem_8 Ω s) κ hfg D
  have hgen : ∀ h_step_43419 : L, Polynomial.aeval h_step_43419 (𝒮.W.map (mvpolyDef_154 c)) = 0 →
      Polynomial.aeval h_step_43419 (p * aux_decl_360 𝒮 c) = 0 := by
    intro h_step_43419 hW
    rw [← mvpoly_poly_eq_of_localization_lem] at hW ⊢
    by_cases hu : aux_sym_9076 T h_step_43419 (aux_decl_360 𝒮 c) = 0
    · rw [map_mul, hu, mul_zero]
    have h_step_30317 := (aux_iff_lem_851 𝒮 c T h_step_43419).2 ⟨hW, hu⟩
    have htan := of_derivation_mvpoly_lem_8 h_step_44231 𝒮 ρ (algebraMap Ω L ∘ c) T h_step_43419 (algebraMap Ω L ∘ z) d
      (fun k => by
        simpa [IsScalarTower.algebraMap_apply κ Ω L] using h_step_46578 ⟨c k, hc k⟩)
      h_step_53920 h_step_30317 (hvalid L T h_step_43419 h_step_30317).1 i
    have h := hp L T h_step_43419 hu
    rw [show aux_sym_10816 𝒮 ρ c z i L T h_step_43419 = 0 from htan, mul_zero] at h
    rw [map_mul, ← h, zero_mul]
  obtain ⟨hW, hu⟩ := (aux_iff_lem_851 𝒮 c t ϑ).1 hreg
  have hP := hroots Ω s _ _ (𝒮.monic.map _) hgen S' t ϑ hW
  have hp0 : aux_sym_9076 t ϑ p = 0 := by
    have : aux_sym_9076 t ϑ (p * aux_decl_360 𝒮 c) = 0 := hP
    simpa [hu] using this
  have h := hp S' t ϑ hu
  rw [hp0] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hu)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
