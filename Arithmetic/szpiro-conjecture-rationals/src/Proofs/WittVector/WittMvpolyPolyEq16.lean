module
public import Proofs.General.AuxLemmas67

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.Core

theorem mvpoly_lem_274 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (x : ι' → S) (e : ι → ι') :
    (aux_sym_3563 c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) e)).toRingHom = aux_sym_3563 c (x ∘ e) := by
  refine RingHom.ext fun P => ?_
  show MvPolynomial.eval₂ _ _ (MvPolynomial.rename _ P) = MvPolynomial.eval₂ _ _ P
  rw [MvPolynomial.eval₂_rename, Sum.elim_comp_map]
  rfl

theorem coeff_ne_zero_lem_13 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {w : WittVector p S} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem coeff_of_witt_prime_lem_2 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {w : WittVector p S} (hw : IsUnit w) :
    IsUnit (w.coeff 0) :=
  hw.map (WittVector.constantCoeff (p := p) (R := S))

theorem mvpoly_eq_lem_213 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (v : ι) :
    aux_sym_3563 c x (MvPolynomial.X (Sum.inr v)) = x v := by
  show MvPolynomial.eval₂ _ _ (MvPolynomial.X _) = _
  rw [MvPolynomial.eval₂_X]
  rfl

theorem aux_lem_14838 : auxDef_5084 := by
  intro h_step_18883 h_step_51418 δ n
  obtain ⟨aux_sym_10311, h_step_54585⟩ := h_step_18883 δ n
  refine ⟨aux_sym_10311, ?_⟩
  intro γ σ ν η ζ φ _ _ 𝒜 aux_sym_6518 k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW h_step_51707 h_step_35614 h_step_52543 hR1 h_step_2433 aux_sym_4336 hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (aux_sym_6542 (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ aux_sym_6542
  have hcomp : (aux_sym_3563 c x).comp up = aux_sym_3563 c x' := mvpoly_lem_274 c x aux_sym_6542
  have aux_sym_8159 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (aux_sym_3563 c x) t = aux_sym_7206 c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have h_step_41414 : (mvpolyOptionSumDef_2 𝒜 δ f).W = 𝒜.W.map up := rfl
  have h_step_27954 : ∀ i, (mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_7331 i = (𝒜.aux_sym_7331 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_step_3159 : ∀ i, (mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_5344 i = (𝒜.aux_sym_5344 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_step_29980 : ∀ i, (mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_5578 i = (𝒜.aux_sym_5578 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_step_5525 : ∀ j, (mvpolyOptionSumDef_2 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have h_step_36186 : (mvpolyOptionSumDef_2 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have h_step_14152 : aux_sym_3563 c x (mvpolyOptionSumDef_2 𝒜 δ f).D = aux_sym_3563 c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have h_step_36925 : aux_sym_3563 c x (mvpolyOptionSumDef_2 𝒜 δ f).β = x (aux_sym_2944 f (.inr (.inr 1))) := mvpoly_eq_lem_213 c x _
  have hunit : IsUnit (aux_sym_3563 c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨h_step_32482, h_step_48238, h_step_51260, h_step_41569⟩ := (h_step_35614 (WittVector p Ω) (aux_sym_3563 c x)).1 hunit
  have h_step_52837 : IsUnit (aux_sym_3563 c x' 𝒜.D) := h_step_14152 ▸ h_step_32482
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := h_step_51418 p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have h_step_35340 : ((mvpolyOptionSumDef_2 𝒜 δ f).W.map (aux_sym_3563 c x)).Monic := by
    rw [h_step_41414]
    exact (𝒜.monic.1.map up).map _
  have h_step_13783 : ∀ i, (((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_7331 i).map (aux_sym_3563 c x)).Monic := by
    intro i
    rw [h_step_27954]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, h_step_27300⟩ := roots _ h_step_35340 h_step_51260
  choose ρ hρ h_step_31008 using fun i => roots _ (h_step_13783 i) (h_step_41569 i)
  have h_step_48627 : ((mvpolyOptionSumDef_2 𝒜 δ f).W.map (aux_sym_3563 c x)).natDegree = 𝒜.W.natDegree := by
    rw [h_step_41414, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have h_step_12467 : ∀ i, (((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_7331 i).map (aux_sym_3563 c x)).natDegree = (𝒜.aux_sym_7331 (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [h_step_27954, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((mvpolyOptionSumDef_2 𝒜 δ f).W.map (aux_sym_3563 c x)).natDegree) := ⟨⟨0, by rw [h_step_48627]; exact hW⟩⟩
  have h_step_9183 : ∀ a, aux_sym_7206 c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((mvpolyOptionSumDef_2 𝒜 δ f).W.map (aux_sym_3563 c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, h_step_41414, aux_sym_8159] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_5344 i).eval₂ (aux_sym_3563 c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_7331 i).map (aux_sym_3563 c x)).eval (((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_5344 i).eval₂ (aux_sym_3563 c x) (Θ a)) = 0 := by
      rw [eval_map, h_step_27954, h_step_3159, aux_sym_8159, aux_sym_8159]
      exact (h_step_52543 (WittVector p Ω) x' (Θ a) h_step_52837 (h_step_9183 a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (mvpolyOptionSumDef_2 𝒜 δ f).AuxNs4126 (aux_sym_3563 c x) (Fin ((mvpolyOptionSumDef_2 𝒜 δ f).W.map (aux_sym_3563 c x)).natDegree)
      (fun i => Fin (((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_7331 i).map (aux_sym_3563 c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨h_step_27300, h_step_31008⟩, aux_sym_9828 := ⟨hΘ, hρ⟩, aux_sym_5344 := hs }
  obtain ⟨T, r', h_step_17833, h_step_6258, hr', hrange⟩ := ((h_step_35614 (WittVector p Ω) (aux_sym_3563 c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, h_step_42738, h_step_49283, h_step_15173, h_step_31216⟩ := h_step_17833
  have h_step_12771 : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have h_step_39156 : T.aux_sym_4531 ⊆ Set.range r := by
    rw [← h_step_12771, hrange]
  have h_step_43645 : T.vp.coeff 0 ≠ 0 := by
    rw [h_step_42738]
    exact coeff_ne_zero_lem_13 h_step_48238
  have hcard : ∀ i, Fintype.card (Fin (((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_7331 i).map (aux_sym_3563 c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, h_step_12467]
    exact h_step_51707 i
  have h_step_7688 : ∀ a, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (aux_sym_1256.aux_sym_7932 p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine aux_sym_4336 Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (coeff_of_witt_prime_lem_2 h_step_52837) (fun j _ => by rw [h_step_9183 a]) ?_ ?_ ?_
    · intro j
      have h := (h_step_31216 a).2.2 j
      rw [h_step_14152, h_step_5525, aux_sym_8159] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : aux_sym_3563 c x' 𝒜.D * T.z i (T.s i a) =
          aux_sym_7206 c x' (aux_sym_7206 c x' (Θ a) (𝒜.aux_sym_5344 (f.getD 𝒜.inf) i)) (𝒜.aux_sym_5578 (f.getD 𝒜.inf) i) := by
        have h := (h_step_15173 i (T.s i a)).2.2
        rw [h_step_14152] at h
        rw [h, hTs]
        show ((mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_5578 i).eval₂ (aux_sym_3563 c x) (ρ i (s i a)) = _
        rw [← hs i a, h_step_29980, h_step_3159, aux_sym_8159, aux_sym_8159]
      exact fun j _ => by rw [e]
    · have h := (h_step_31216 a).2.1
      rw [h_step_14152, h_step_36186, aux_sym_8159] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := h_step_54585 p (aux_sym_1256.aux_sym_7932 p) Ω aux_sym_6518 k η ζ _ (Fin M) _ T r
    (ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀) R hn hcard h_step_6258 h_step_43645 h_step_39156 hR1 h_step_2433 h_step_7688
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, h_step_49283, h_step_36925]
  rfl

end aux_sym_5167.aux_sym_10678.Loc
