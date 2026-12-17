module
public import Mathlib

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2606

open Matrix

private theorem alg_hom_eq_of_matrix_ring_hom_lem {S S' : Type} [CommRing S] [CommRing S'] [Algebra ℚ S] [Algebra ℚ S']
    {n : Type} [Fintype n] (f : S →+* S') (M : Matrix n n ℚ) (x : n → S) :
    (fun p => f ((M.map (algebraMap ℚ S) *ᵥ x) p)) = M.map (algebraMap ℚ S') *ᵥ fun p => f (x p) := by
  funext p
  have h : (M.map (algebraMap ℚ S)).map f = M.map (algebraMap ℚ S') := by
    ext a b
    exact RingHom.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ S)) (algebraMap ℚ S')) (M a b)
  rw [RingHom.map_mulVec, h]
  rfl

private theorem eventually_filter_iff_of_alg_hom_lem {E : Type} [Field E] {I : Type} (𝒰 : Ultrafilter I) {L : Type} [Field L]
    [Algebra E L] (g : (I → E) →ₐ[E] L) (hg : ∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0)
    {a b : I → E} : g a = g b ↔ ∀ᶠ i in (𝒰 : Filter I), a i = b i := by
  rw [← sub_eq_zero, ← map_sub, hg]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem matrix_submodule_ne_zero_of_ring_hom_lem {E : Type} [Field E] [CharZero E] (σ : E ≃+* E) {n : Type} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℚ)
    (hE : ∃ j : ℕ, j ≠ 0 ∧ ∀ T : Submodule E (n → E),
      (∀ v ∈ T, ∃ u ∈ T, (fun i => σ (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, ((A ^ j).map (algebraMap ℚ E)).mulVec v ∈ T)
    {I : Type} (𝒰 : Ultrafilter I) {L : Type} [Field L] [Algebra E L] [CharZero L]
    (g : (I → E) →ₐ[E] L) (hgs : Function.Surjective g) (hg : ∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0)
    (s : L ≃+* L) (hs : ∀ a, s (g a) = g fun i => σ (a i)) :
    ∃ j : ℕ, j ≠ 0 ∧ ∀ T : Submodule L (n → L),
      (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ L)).mulVec u) →
        ∀ v ∈ T, (fun i => s^[j] (v i)) ∈ T := by
  classical
  obtain ⟨j, hj0, hj⟩ := hE
  refine ⟨j, hj0, fun T hT => ?_⟩
  obtain ⟨m, e, he⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian T)
  have h_step_14050 : ∀ k, e k ∈ T := fun k => he ▸ Submodule.subset_span (Set.mem_range_self k)
  have hrel : ∀ k, ∃ c : Fin m → L, (fun p => s (e k p)) = A.map (algebraMap ℚ L) *ᵥ ∑ l, c l • e l := by
    intro k
    obtain ⟨u, hu, aux_sym_10045⟩ := hT (e k) (h_step_14050 k)
    rw [← he] at hu
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hu
    exact ⟨c, aux_sym_10045⟩
  choose c hc using hrel
  choose ev aux_sym_398 using fun (k : Fin m) (p : n) => hgs (e k p)
  choose aux_sym_3836 h_step_8070 using fun (k l : Fin m) => hgs (c k l)
  have hx : ∀ k, (fun p => g ((∑ l, aux_sym_3836 k l • ev l) p)) = ∑ l, c k l • e l := by
    intro k
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, h_step_8070, aux_sym_398]
  have h_step_39394 : ∀ᶠ i in (𝒰 : Filter I), ∀ k p,
      σ (ev k p i) = ((A.map (algebraMap ℚ (I → E)) *ᵥ ∑ l, aux_sym_3836 k l • ev l) p) i := by
    refine Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun p => ?_
    refine (eventually_filter_iff_of_alg_hom_lem 𝒰 g hg (a := fun i => σ (ev k p i))
      (b := (A.map (algebraMap ℚ (I → E)) *ᵥ ∑ l, aux_sym_3836 k l • ev l) p)).1 ?_
    have h_step_54076 : s (e k p) = (A.map (algebraMap ℚ L) *ᵥ ∑ l, c k l • e l) p := congrFun (hc k) p
    rw [← hs, aux_sym_398, h_step_54076, ← hx k]
    exact (congrFun (alg_hom_eq_of_matrix_ring_hom_lem (g : (I → E) →+* L) A (∑ l, aux_sym_3836 k l • ev l)) p).symm
  have h_step_52168 : ∀ i, (∀ k p, σ (ev k p i) = ((A.map (algebraMap ℚ (I → E)) *ᵥ ∑ l, aux_sym_3836 k l • ev l) p) i) →
      ∀ k, ∃ d : Fin m → E,
        ∑ l, d l • (fun q => ev l q i) = (A ^ j).map (algebraMap ℚ E) *ᵥ fun q => ev k q i := by
    intro i hi
    obtain ⟨f, hf⟩ : ∃ f : Fin m → n → E, f = fun k q => ev k q i := ⟨_, rfl⟩
    have hsum : ∀ k, (∑ l, aux_sym_3836 k l i • f l) = fun q => (∑ l, aux_sym_3836 k l • ev l) q i := by
      intro k
      funext q
      simp only [hf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    have hri : ∀ k, A.map (algebraMap ℚ E) *ᵥ (∑ l, aux_sym_3836 k l i • f l) = fun p => σ (f k p) := by
      intro k
      funext p
      have h3 : ((A.map (algebraMap ℚ (I → E)) *ᵥ ∑ l, aux_sym_3836 k l • ev l) p) i =
          (A.map (algebraMap ℚ E) *ᵥ fun q => (∑ l, aux_sym_3836 k l • ev l) q i) p :=
        congrFun (alg_hom_eq_of_matrix_ring_hom_lem (Pi.evalRingHom (fun _ : I => E) i) A (∑ l, aux_sym_3836 k l • ev l)) p
      rw [hsum k, ← h3, ← hi k p, hf]
    have hTi : ∀ v ∈ Submodule.span E (Set.range f), ∃ u ∈ Submodule.span E (Set.range f),
        (fun p => σ (v p)) = A.map (algebraMap ℚ E) *ᵥ u := by
      intro v aux_sym_6589
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp aux_sym_6589
      refine ⟨∑ k, σ (a k) • ∑ l, aux_sym_3836 k l i • f l, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))), ?_⟩
      rw [Matrix.mulVec_sum]
      funext p
      simp only [Matrix.mulVec_smul, hri, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    intro k
    have hk := hj _ hTi (f k) (Submodule.subset_span (Set.mem_range_self k))
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hk
    exact ⟨d, by simpa only [hf] using hd⟩
  have hD : ∀ i k, ∃ d : Fin m → E,
      (∀ k p, σ (ev k p i) = ((A.map (algebraMap ℚ (I → E)) *ᵥ ∑ l, aux_sym_3836 k l • ev l) p) i) →
        ∑ l, d l • (fun q => ev l q i) = (A ^ j).map (algebraMap ℚ E) *ᵥ fun q => ev k q i := by
    intro i k
    by_cases h : ∀ k p, σ (ev k p i) = ((A.map (algebraMap ℚ (I → E)) *ᵥ ∑ l, aux_sym_3836 k l • ev l) p) i
    · obtain ⟨d, hd⟩ := h_step_52168 i h k
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose D hD using hD
  have h_step_7165 : ∀ k, (A ^ j).map (algebraMap ℚ L) *ᵥ e k = ∑ l, g (fun i => D i k l) • e l := by
    intro k
    have aux_sym_7719 : e k = fun p => g (ev k p) := funext fun p => (aux_sym_398 k p).symm
    funext p
    have h1 : ((A ^ j).map (algebraMap ℚ L) *ᵥ e k) p = g (((A ^ j).map (algebraMap ℚ (I → E)) *ᵥ ev k) p) := by
      rw [aux_sym_7719]
      exact (congrFun (alg_hom_eq_of_matrix_ring_hom_lem (g : (I → E) →+* L) (A ^ j) (ev k)) p).symm
    have h2 : (∑ l, g (fun i => D i k l) • e l) p = g ((∑ l, (fun i => D i k l) • ev l) p) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, aux_sym_398]
    rw [h1, h2, eventually_filter_iff_of_alg_hom_lem 𝒰 g hg]
    filter_upwards [h_step_39394] with i hi
    have h4 : (∑ l, D i k l • fun q => ev l q i) p = ((A ^ j).map (algebraMap ℚ E) *ᵥ fun q => ev k q i) p :=
      congrFun (hD i k hi) p
    have h3 : (((A ^ j).map (algebraMap ℚ (I → E)) *ᵥ ev k) p) i =
        ((A ^ j).map (algebraMap ℚ E) *ᵥ fun q => ev k q i) p :=
      congrFun (alg_hom_eq_of_matrix_ring_hom_lem (Pi.evalRingHom (fun _ : I => E) i) (A ^ j) (ev k)) p
    rw [h3, ← h4]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  have hinv : ∀ v ∈ T, (A ^ j).map (algebraMap ℚ L) *ᵥ v ∈ T := by
    have hle : T ≤ T.comap (Matrix.mulVecLin ((A ^ j).map (algebraMap ℚ L))) := by
      calc T = Submodule.span L (Set.range e) := he.symm
        _ ≤ _ := Submodule.span_le.2 (by
          rintro _ ⟨k, rfl⟩
          simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
          rw [h_step_7165 k]
          exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (h_step_14050 l))
    exact fun v aux_sym_6589 => hle aux_sym_6589
  have aux_sym_5406 : ∀ r : ℕ, ∀ v ∈ T, ∃ w ∈ T, (fun p => s^[r] (v p)) = (A ^ r).map (algebraMap ℚ L) *ᵥ w := by
    intro r
    induction r with
    | zero => intro v aux_sym_6589; exact ⟨v, aux_sym_6589, by simp⟩
    | succ r ih =>
      intro v aux_sym_6589
      obtain ⟨w, hw, hvw⟩ := ih v aux_sym_6589
      obtain ⟨u, hu, hwu⟩ := hT w hw
      refine ⟨u, hu, ?_⟩
      have hvw' : ∀ p, s^[r] (v p) = ((A ^ r).map (algebraMap ℚ L) *ᵥ w) p := fun p => congrFun hvw p
      have hcomm : ∀ p, s (((A ^ r).map (algebraMap ℚ L) *ᵥ w) p) =
          ((A ^ r).map (algebraMap ℚ L) *ᵥ fun p => s (w p)) p :=
        fun p => congrFun (alg_hom_eq_of_matrix_ring_hom_lem (s : L →+* L) (A ^ r) w) p
      funext p
      rw [Function.iterate_succ_apply', hvw' p, hcomm p, hwu, Matrix.mulVec_mulVec, pow_succ, Matrix.map_mul]
  intro v aux_sym_6589
  obtain ⟨w, hw, hvw⟩ := aux_sym_5406 j v aux_sym_6589
  rw [hvw]
  exact hinv w hw

end AuxNs3019.AuxNs3294.AuxNs2606
