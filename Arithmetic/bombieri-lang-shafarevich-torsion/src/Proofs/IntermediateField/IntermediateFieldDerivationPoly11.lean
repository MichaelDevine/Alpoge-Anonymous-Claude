import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly53
import Proofs.IntermediateField.IntermediateFieldValuationDerivation5
import Proofs.General.AuxLemmas582

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.S

namespace IntermediateFieldDerivationNs49

section Lie

variable {C : Type} [Field C] [CharZero C]

theorem aux_lem_14621 (P : (Fin 3 → C) → Prop) (aux_sym_1264 : ∀ p q, P p → P q → P (p + q))
    (aux_sym_2955 : ∀ (t : C) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact aux_sym_1264 _ _ (aux_sym_1264 _ _ (aux_sym_2955 _ _ h0) (aux_sym_2955 _ _ h1)) (aux_sym_2955 _ _ h2)

theorem aux_eq_zero_lem_1445 (p : Fin 3 → C) : aux_sym_1028 p 0 = 0 := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem aux_eq_zero_lem_1668 (p : Fin 3 → C) : aux_sym_1028 0 p = 0 := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem aux_eq_lem_13034 : aux_sym_1028 (![1, 0, 0] : Fin 3 → C) ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem aux_eq_lem_15355 : (1 / 2 : C) • aux_sym_1028 (![1, 0, 0] : Fin 3 → C) ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem aux_eq_lem_11331 : (-1 : C) • aux_sym_1028 (![0, 0, 1] : Fin 3 → C) ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem aux_eq_lem_6692 : (-1 / 2 : C) • aux_sym_1028 (![0, 0, 1] : Fin 3 → C) ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem aux_lem_29204 (P : (Fin 3 → C) → Prop) (aux_sym_1264 : ∀ p q, P p → P q → P (p + q))
    (aux_sym_2955 : ∀ (t : C) p, P p → P (t • p)) (h_step_42392 : ∀ r p, P p → P (aux_sym_1028 r p)) (p : Fin 3 → C)
    (hp : P p) (aux_sym_8036 : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply aux_sym_8036; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : C) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact aux_sym_2955 _ _ hp
      · have e : ((p 1)⁻¹ : C) • aux_sym_1028 ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [aux_sym_1028, h1, h2]
        rw [← e]; exact aux_sym_2955 _ _ (h_step_42392 _ _ hp)
    · have e : ((2 * p 2)⁻¹ : C) • aux_sym_1028 ![1, 0, 0] (aux_sym_1028 ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [aux_sym_1028] <;> field_simp
      rw [← e]; exact aux_sym_2955 _ _ (h_step_42392 _ _ (h_step_42392 _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← aux_eq_lem_6692]; exact aux_sym_2955 _ _ (h_step_42392 _ _ he0)
  have aux_sym_5187 : P ![0, 0, 1] := by
    rw [← aux_eq_lem_11331]; exact aux_sym_2955 _ _ (h_step_42392 _ _ he1)
  exact aux_lem_14621 P aux_sym_1264 aux_sym_2955 he0 he1 aux_sym_5187

variable {ι : Type}

theorem linear_map_eq_of_submodule_lem_3 (h : Submodule C (ι → Fin 3 → C)) (h_step_42392 : ∀ u ∈ h, ∀ v ∈ h, auxDef_6151 u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) (i k : ι)
    (aux_sym_5181 : ∀ u ∈ h, u i = 0 → u k = 0) :
    ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
      (∀ p q, θ (aux_sym_1028 p q) = aux_sym_1028 (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i) := by
  choose F hFg hFi using fun p => hsurj i p
  have key : ∀ u ∈ h, F (u i) k = u k := by
    intro u hu
    have hd := h.sub_mem (hFg (u i)) hu
    have := aux_sym_5181 _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → C) →ₗ[C] (Fin 3 → C) :=
    { toFun := fun p => F p k
      map_add' := fun p q => by
        have := key _ (h.add_mem (hFg p) (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (h.smul_mem t (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p k := fun _ => rfl
  have h_step_51683 : Function.Surjective L := by
    intro q
    obtain ⟨u, hu, h_step_27189⟩ := hsurj k q
    exact ⟨u i, by rw [hL, key u hu, h_step_27189]⟩
  have h_step_15524 : Function.Injective L := LinearMap.injective_iff_surjective.mpr h_step_51683
  have hbij : Function.Bijective L := ⟨h_step_15524, h_step_51683⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p q => ?_, fun u hu => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (h_step_42392 _ (hFg p) _ (hFg q))
    simp only [auxDef_6151, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key u hu).symm

theorem eq_of_submodule_lem_41 [Fintype ι] (h : Submodule C (ι → Fin 3 → C))
    (h_step_42392 : ∀ u ∈ h, ∀ v ∈ h, auxDef_6151 u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q)
    (hN : ∀ i k : ι, i ≠ k → ∃ u ∈ h, u i = 0 ∧ u k ≠ 0) : h = ⊤ := by
  classical
  have aux_sym_2577 : ∀ a b : ι, a ≠ b → ∀ p, ∃ u ∈ h, u a = 0 ∧ u b = p := by
    intro a b hab
    obtain ⟨u0, hu0, h_step_5030, h_step_40639⟩ := hN a b hab
    refine aux_lem_29204 (fun q => ∃ u ∈ h, u a = 0 ∧ u b = q) ?_ ?_ ?_ (u0 b)
      ⟨u0, hu0, h_step_5030, rfl⟩ h_step_40639
    · rintro p q ⟨u, hu, ha, hb⟩ ⟨u', hu', ha', hb'⟩
      exact ⟨u + u', h.add_mem hu hu', by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨u, hu, ha, hb⟩
      exact ⟨t • u, h.smul_mem t hu, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨u, hu, ha, hb⟩
      obtain ⟨w, hw, hwb⟩ := hsurj b r
      refine ⟨auxDef_6151 w u, h_step_42392 _ hw _ hu, ?_, ?_⟩
      · simp only [auxDef_6151, ha, aux_eq_zero_lem_1445]
      · simp only [auxDef_6151, hb, hwb]
  have aux_sym_8847 : ∀ (A : Finset ι) (b : ι), b ∉ A → ∀ p, ∃ u ∈ h, u b = p ∧ ∀ a ∈ A, u a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨u, hu, hb⟩ := hsurj b p
      exact ⟨u, hu, hb, by simp⟩
    | @insert a A h_step_43564 ih =>
      intro b hb
      have hba : b ≠ a := fun e => hb (e ▸ Finset.mem_insert_self _ _)
      have h_step_11398 : b ∉ A := fun e => hb (Finset.mem_insert_of_mem e)
      have key : ∀ r q, ∃ u ∈ h, u b = aux_sym_1028 r q ∧ ∀ x ∈ insert a A, u x = 0 := by
        intro r q
        obtain ⟨w, hw, hwb, h_step_3140⟩ := ih b h_step_11398 r
        obtain ⟨z, hz, hza, hzb⟩ := aux_sym_2577 a b (Ne.symm hba) q
        refine ⟨auxDef_6151 w z, h_step_42392 _ hw _ hz, by simp only [auxDef_6151, hwb, hzb], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [auxDef_6151, hza, aux_eq_zero_lem_1445]
        · simp only [auxDef_6151, h_step_3140 x hx, aux_eq_zero_lem_1668]
      refine aux_lem_14621 (fun q => ∃ u ∈ h, u b = q ∧ ∀ x ∈ insert a A, u x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨u, hu, hb1, hb2⟩ ⟨u', hu', h_step_27555, hb2'⟩
        exact ⟨u + u', h.add_mem hu hu', by simp [hb1, h_step_27555],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨u, hu, hb1, hb2⟩
        exact ⟨t • u, h.smul_mem t hu, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨u, hu, hb1.trans aux_eq_lem_13034, hb2⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, aux_eq_lem_15355],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, aux_eq_lem_11331],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  rw [eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  refine h.sum_mem fun b _ => ?_
  obtain ⟨u, hu, hb, hz⟩ := aux_sym_8847 (Finset.univ.erase b) b (by simp) (v b)
  have e : u = Pi.single b (v b) := by
    funext x
    by_cases hx : x = b
    · subst hx; simp [hb]
    · rw [hz x (by simp [hx]), Pi.single_eq_of_ne hx]
  rw [← e]; exact hu

end Lie

end IntermediateFieldDerivationNs49

theorem aux_lem_12285 : aux_sym_2662.S.aux_sym_8303 := by
  intro C _ _ ι _ h h_step_42392 aux_sym_8036 hsurj
  classical
  by_contra hcon
  apply aux_sym_8036
  refine IntermediateFieldDerivationNs49.eq_of_submodule_lem_41 h h_step_42392 hsurj fun i k hik => ?_
  by_contra hno
  push_neg at hno
  exact hcon ⟨i, k, hik, IntermediateFieldDerivationNs49.linear_map_eq_of_submodule_lem_3 h h_step_42392 hsurj i k hno⟩

end aux_sym_2662.S

namespace aux_sym_2662.S

namespace IntermediateFieldDerivationNs49

section Omega

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem aux_eq_lem_552 (u : ι → Fin 3 → C) (i : ι) (j : Fin 3) :
    aux_sym_240 C K ι u i j = algebraMap C K (u i j) := rfl

theorem aux_eq_zero_lem_1730 (h3f : derivationDef_102) (t l s r : K) : omega (C := C) t l s r 0 = 0 := by
  have e := h3f C K t l s r 1 0 0
  simpa using e

def aux_sym_9036 (h3f : derivationDef_102) (t l s r : ι → K) : Derivation C K K →ₗ[K] (ι → Fin 3 → K) where
  toFun δ := derivationDef_93 t l s r δ
  map_add' δ δ' := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) 1 δ δ'
    simpa [derivationDef_93] using e
  map_smul' f δ := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) f δ 0
    simpa [derivationDef_93, aux_eq_zero_lem_1730 h3f] using e

theorem eq_of_derivation_lem_272 (h3f : derivationDef_102) (t l s r : ι → K) (δ : Derivation C K K) :
    aux_sym_9036 h3f t l s r δ = derivationDef_93 t l s r δ := rfl

theorem linear_map_eq_lem_2 (h3f : derivationDef_102) (t l s r : ι → K) :
    submoduleDef_11 C t l s r = LinearMap.range (aux_sym_9036 (C := C) h3f t l s r) := by
  unfold submoduleDef_11
  rw [show Set.range (derivationDef_93 (C := C) t l s r) = Set.range (aux_sym_9036 (C := C) h3f t l s r) from rfl,
    ← LinearMap.coe_range, Submodule.span_eq]

theorem aux_iff_lem_963 (h3f : derivationDef_102) (t l s r : ι → K) (v : ι → Fin 3 → K) :
    v ∈ submoduleDef_11 C t l s r ↔ ∃ δ : Derivation C K K, derivationDef_93 t l s r δ = v := by
  rw [linear_map_eq_lem_2 h3f]; rfl

theorem aux_lem_20762 (u v : Fin 3 → C) :
    aux_sym_1028 (fun j => algebraMap C K (u j)) (fun j => algebraMap C K (v j)) =
      fun j => algebraMap C K (aux_sym_1028 u v j) := by
  funext j; fin_cases j <;> simp [aux_sym_1028, map_ofNat]

theorem submodule_eq_lem_21 [Fintype ι] : Submodule.span K (Set.range (aux_sym_240 C K ι)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro v _
  have e : v = ∑ i, ∑ j : Fin 3, v i j • aux_sym_240 C K ι (fun a b => if a = i ∧ b = j then (1 : C) else 0) := by
    funext a b
    simp [aux_eq_lem_552, Finset.sum_apply, ite_and, apply_ite (algebraMap C K), Finset.sum_ite_eq]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem eq_zero_of_derivation_lem_73 (h3a : derivationDef_25) {t l s r : ι → K} {aux_sym_9779 : Set (Derivation C K K)}
    (hs : Std C K ι t l s r aux_sym_9779) (D : Derivation C K K) (hD : D ∈ aux_sym_9779) :
    derivationDef_93 t l s r D = 0 := by
  funext i
  obtain ⟨e1, e2, aux_sym_7858⟩ := hs.aux_sym_2835 D hD i
  exact h3a C K (t i) (l i) (s i) (r i) D (hs.aux_sym_3038 i) e1 e2 aux_sym_7858

end Omega

end IntermediateFieldDerivationNs49

open IntermediateFieldDerivationNs49 in
theorem aux_lem_10160 (h_step_9404 : intermediateFieldDerivationFinrankDef) (h3a : derivationDef_25) (h3f : derivationDef_102) : derivationCardDef_3 := by
  intro C K _ _ _ _ _ _ ι _ t l s r aux_sym_9779 hs hr hU
  obtain ⟨hfin, hle⟩ := h_step_9404 C K hs.fg
  obtain ⟨D, hD, hD0⟩ := hs.ne
  set ω := aux_sym_9036 (C := C) h3f t l s r
  have hsurj : LinearMap.range ω = ⊤ := by rw [← linear_map_eq_lem_2 h3f]; exact hU
  have aux_sym_5181 : LinearMap.ker ω ≠ ⊥ := by
    intro hb
    apply hD0
    have : D ∈ LinearMap.ker ω := eq_zero_of_derivation_lem_73 h3a hs D hD
    rw [hb] at this
    exact this
  have hrn := LinearMap.finrank_range_add_finrank_ker ω
  rw [hsurj, finrank_top] at hrn
  have hpos : 0 < Module.finrank K (LinearMap.ker ω) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact aux_sym_5181 (Submodule.finrank_eq_zero.mp h0)
  have hdim : Module.finrank K (ι → Fin 3 → K) = Fintype.card ι * 3 := by
    simp [Module.finrank_pi_fintype]
  have h1 : ((Module.finrank K (Derivation C K K) : ℕ) : ℕ∞) ≤ 3 * (Fintype.card ι : ℕ∞) :=
    hle.trans hr
  have h2 : Module.finrank K (Derivation C K K) ≤ 3 * Fintype.card ι := by exact_mod_cast h1
  omega

open IntermediateFieldDerivationNs49 in
theorem aux_lem_27762 (h_step_45048 : derivationCardDef_3) : derivationCardDef_4 := by
  intro C K _ _ _ _ _ _ ι _ t l s r aux_sym_9779 hs hr htop
  apply h_step_45048 C K ι t l s r aux_sym_9779 hs hr
  rw [eq_top_iff, ← submodule_eq_lem_21 (C := C) (K := K) (ι := ι)]
  rw [Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  have : u ∈ aux_sym_48 C t l s r := by rw [htop]; trivial
  exact this

open IntermediateFieldDerivationNs49 in
theorem aux_lem_23875 (h_step_13057 : derivationDef_19) (h3f : derivationDef_102) : derivationDef_125 := by
  intro C K _ _ _ _ _ _ ι _ t l s r aux_sym_9779 hs u hu v aux_sym_6589
  have hu' : aux_sym_240 C K ι u ∈ submoduleDef_11 C t l s r := hu
  have hv' : aux_sym_240 C K ι v ∈ submoduleDef_11 C t l s r := aux_sym_6589
  rw [aux_iff_lem_963 h3f] at hu' hv'
  obtain ⟨δ, hδ⟩ := hu'
  obtain ⟨δ', aux_sym_5513⟩ := hv'
  show aux_sym_240 C K ι (auxDef_6151 u v) ∈ submoduleDef_11 C t l s r
  rw [aux_iff_lem_963 h3f]
  refine ⟨⁅δ, δ'⁆, ?_⟩
  funext i
  have e := h_step_13057 C K (t i) (l i) (s i) (r i) δ δ' (hs.aux_sym_3038 i) (hs.fld_2831 i) (hs.fld_1668 i)
  have e1 : omega (t i) (l i) (s i) (r i) δ = fun j => algebraMap C K (u i j) :=
    congrFun hδ i
  have e2 : omega (t i) (l i) (s i) (r i) δ' = fun j => algebraMap C K (v i j) :=
    congrFun aux_sym_5513 i
  show omega (t i) (l i) (s i) (r i) ⁅δ, δ'⁆ = fun j => algebraMap C K (aux_sym_1028 (u i) (v i) j)
  rw [e, e1, e2, aux_lem_20762]
  funext j
  simp

end aux_sym_2662.S

namespace aux_sym_2662.S

namespace IntermediateFieldDerivationNs49

section Stable

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

def aux_sym_3308 (D : Derivation C K K) (v : ι → Fin 3 → K) : ι → Fin 3 → K := fun i j => D (v i j)

theorem mem_of_derivation_lem_20 (h3a : derivationDef_25) (h_step_13057 : derivationDef_19) (h3f : derivationDef_102) {t l s r : ι → K}
    {aux_sym_9779 : Set (Derivation C K K)} (hs : Std C K ι t l s r aux_sym_9779) (D : Derivation C K K) (hD : D ∈ aux_sym_9779)
    (v : ι → Fin 3 → K) (aux_sym_6589 : v ∈ submoduleDef_11 C t l s r) : aux_sym_3308 D v ∈ submoduleDef_11 C t l s r := by
  rw [aux_iff_lem_963 h3f] at aux_sym_6589 ⊢
  obtain ⟨δ', rfl⟩ := aux_sym_6589
  refine ⟨⁅D, δ'⁆, ?_⟩
  have h0 := eq_zero_of_derivation_lem_73 h3a hs D hD
  funext i
  have e := h_step_13057 C K (t i) (l i) (s i) (r i) D δ' (hs.aux_sym_3038 i) (hs.fld_2831 i) (hs.fld_1668 i)
  have e0 : omega (t i) (l i) (s i) (r i) D = 0 := congrFun h0 i
  show omega (t i) (l i) (s i) (r i) ⁅D, δ'⁆ = fun j => D (omega (t i) (l i) (s i) (r i) δ' j)
  rw [e, e0, aux_eq_zero_lem_1668]
  funext j
  simp

theorem submodule_le_of_derivation_lem (h3a : derivationDef_25) (h_step_13057 : derivationDef_19) (h3f : derivationDef_102) [Fintype ι] {t l s r : ι → K}
    {aux_sym_9779 : Set (Derivation C K K)} (hs : Std C K ι t l s r aux_sym_9779) :
    submoduleDef_11 C t l s r ≤ Submodule.span K (aux_sym_240 C K ι '' (aux_sym_48 C t l s r : Set (ι → Fin 3 → C))) := by
  classical
  set V := submoduleDef_11 C t l s r
  set W := Submodule.span K (aux_sym_240 C K ι '' (aux_sym_48 C t l s r : Set (ι → Fin 3 → C)))
  let supp : (ι → Fin 3 → K) → Finset (ι × Fin 3) :=
    fun v => Finset.univ.filter fun p => v p.1 p.2 ≠ 0
  have h_step_44377 : ∀ v p, p ∈ supp v ↔ v p.1 p.2 ≠ 0 := fun v p => by simp [supp]
  have h_step_36682 : ∀ v : ι → Fin 3 → K, v ≠ 0 → ∃ p, p ∈ supp v := by
    intro v aux_sym_10642
    by_contra hno
    push_neg at hno
    apply aux_sym_10642
    funext i j
    by_contra aux_sym_8036
    exact hno (i, j) ((h_step_44377 v (i, j)).mpr aux_sym_8036)
  suffices H : ∀ n : ℕ, ∀ v ∈ V, (supp v).card ≤ n → v ∈ W from fun v aux_sym_6589 => H _ v aux_sym_6589 le_rfl
  intro n
  induction n with
  | zero =>
    intro v _ hc
    have : v = 0 := by
      by_contra aux_sym_10642
      obtain ⟨p, hp⟩ := h_step_36682 v aux_sym_10642
      have := Finset.card_pos.mpr ⟨_, hp⟩
      omega
    rw [this]; exact W.zero_mem
  | succ n ih =>
    intro v aux_sym_6589 hc
    by_cases hA : ∃ w ∈ V, w ≠ 0 ∧ supp w ⊆ supp v ∧ (supp w).card < (supp v).card
    · obtain ⟨w, hwV, hw0, hws, hwc⟩ := hA
      have h_step_16462 : w ∈ W := ih w hwV (by omega)
      obtain ⟨p, hp⟩ := h_step_36682 w hw0
      have hwp : w p.1 p.2 ≠ 0 := (h_step_44377 w p).mp hp
      set c := v p.1 p.2 / w p.1 p.2 with h_step_12036
      have hv' : v - c • w ∈ V := V.sub_mem aux_sym_6589 (V.smul_mem c hwV)
      have hsub : supp (v - c • w) ⊆ (supp v).erase p := by
        intro q hq
        rw [h_step_44377] at hq
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro hqp
          apply hq
          rw [hqp]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h_step_12036, div_mul_cancel₀ _ hwp,
            sub_self]
        · rw [h_step_44377]
          intro h_step_508
          apply hq
          have hwq : w q.1 q.2 = 0 := by
            by_contra aux_sym_8036
            exact (h_step_44377 v q).mp (hws ((h_step_44377 w q).mpr aux_sym_8036)) h_step_508
          simp [h_step_508, hwq]
      have hcard : (supp (v - c • w)).card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (hws hp)] at h1
        omega
      have := W.add_mem (ih _ hv' hcard) (W.smul_mem c h_step_16462)
      simpa using this
    · by_cases aux_sym_10642 : v = 0
      · rw [aux_sym_10642]; exact W.zero_mem
      obtain ⟨p, hp⟩ := h_step_36682 v aux_sym_10642
      have hvp : v p.1 p.2 ≠ 0 := (h_step_44377 v p).mp hp
      set u := (v p.1 p.2)⁻¹ • v with h_step_24134
      have huV : u ∈ V := V.smul_mem _ aux_sym_6589
      have aux_sym_10764 : u p.1 p.2 = 1 := by simp [h_step_24134, hvp]
      have hconst : ∀ D ∈ aux_sym_9779, aux_sym_3308 D u = 0 := by
        intro D hD
        by_contra aux_sym_8036
        have h_step_16537 : supp (aux_sym_3308 D u) ⊆ supp v := by
          intro q hq
          rw [h_step_44377] at hq
          rw [h_step_44377]
          intro h_step_508
          apply hq
          simp [aux_sym_3308, h_step_24134, h_step_508]
        apply hA
        refine ⟨aux_sym_3308 D u, mem_of_derivation_lem_20 h3a h_step_13057 h3f hs D hD u huV, aux_sym_8036, h_step_16537, ?_⟩
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset h_step_16537]
        refine ⟨p, hp, ?_⟩
        rw [h_step_44377]
        simp [aux_sym_3308, aux_sym_10764]
      have aux_sym_5181 : ∀ (i : ι) (j : Fin 3), ∃ c : C, algebraMap C K c = u i j := by
        intro i j
        refine hs.ker (u i j) fun D hD => ?_
        have := congrFun (congrFun (hconst D hD) i) j
        simpa [aux_sym_3308] using this
      choose c hc using aux_sym_5181
      have hcu : aux_sym_240 C K ι c = u := by funext i j; exact hc i j
      have h_step_39626 : c ∈ aux_sym_48 C t l s r := by
        show aux_sym_240 C K ι c ∈ V
        rw [hcu]; exact huV
      have hvu : v = v p.1 p.2 • aux_sym_240 C K ι c := by
        rw [hcu, h_step_24134, smul_smul, mul_inv_cancel₀ hvp, one_smul]
      rw [hvu]
      exact W.smul_mem _ (Submodule.subset_span ⟨c, h_step_39626, rfl⟩)

end Stable

end IntermediateFieldDerivationNs49

open IntermediateFieldDerivationNs49 in
theorem aux_lem_18257 (h3a : derivationDef_25) (h_step_13057 : derivationDef_19) (h3f : derivationDef_102) : derivationSubmoduleDef_7 := by
  intro C K _ _ _ _ _ _ ι _ t l s r aux_sym_9779 hs
  apply le_antisymm
  · exact submodule_le_of_derivation_lem h3a h_step_13057 h3f hs
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact hu

end aux_sym_2662.S

namespace aux_sym_2662.S

namespace IntermediateFieldDerivationNs49

section h_step_42835

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem aux_eq_lem_11847 (p p' q : Fin 3 → K) : aux_sym_1028 (p + p') q = aux_sym_1028 p q + aux_sym_1028 p' q := by
  funext j; fin_cases j <;> simp [aux_sym_1028] <;> ring

theorem aux_eq_lem_3738 (c : K) (p q : Fin 3 → K) : aux_sym_1028 (c • p) q = c • aux_sym_1028 p q := by
  funext j; fin_cases j <;> simp [aux_sym_1028] <;> ring

theorem aux_eq_lem_8717 (p q q' : Fin 3 → K) : aux_sym_1028 p (q + q') = aux_sym_1028 p q + aux_sym_1028 p q' := by
  funext j; fin_cases j <;> simp [aux_sym_1028] <;> ring

theorem aux_eq_lem_10540 (c : K) (p q : Fin 3 → K) : aux_sym_1028 p (c • q) = c • aux_sym_1028 p q := by
  funext j; fin_cases j <;> simp [aux_sym_1028] <;> ring

def linearMapDef_47 : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K aux_sym_1028 aux_eq_lem_11847 aux_eq_lem_3738 aux_eq_lem_8717 aux_eq_lem_10540

theorem aux_eq_lem_5166 (p q : Fin 3 → K) : linearMapDef_47 p q = aux_sym_1028 p q := rfl

noncomputable def matrixLinearMapAlgHomDef (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : Matrix (Fin 3) (Fin 3) K :=
  (LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K)

theorem alg_hom_eq_of_linear_map_lem (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (q : Fin 3 → C) :
    matrixLinearMapAlgHomDef (K := K) θ *ᵥ (fun j => algebraMap C K (q j)) = fun j => algebraMap C K (θ q j) := by
  funext j
  show ((LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K) *ᵥ (algebraMap C K ∘ q)) j = _
  rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

theorem alg_hom_eq_lem_417 (a : Fin 3) :
    (Pi.single a (1 : K) : Fin 3 → K) = fun j => algebraMap C K ((Pi.single a (1 : C) : Fin 3 → C) j) := by
  funext j
  by_cases h : j = a
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem eq_of_linear_map_lem_43 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (aux_sym_1028 p q) = aux_sym_1028 (θ p) (θ q))
    (p q : Fin 3 → K) : aux_sym_1028 (matrixLinearMapAlgHomDef θ *ᵥ p) (matrixLinearMapAlgHomDef θ *ᵥ q) = matrixLinearMapAlgHomDef θ *ᵥ aux_sym_1028 p q := by
  have key : (linearMapDef_47 (K := K)).compl₁₂ (matrixLinearMapAlgHomDef (K := K) θ).mulVecLin (matrixLinearMapAlgHomDef (K := K) θ).mulVecLin =
      (linearMapDef_47 (K := K)).compr₂ (matrixLinearMapAlgHomDef (K := K) θ).mulVecLin := by
    refine LinearMap.ext_basis (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) fun a b => ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
      Pi.basisFun_apply, aux_eq_lem_5166]
    rw [alg_hom_eq_lem_417 (C := C) a, alg_hom_eq_lem_417 (C := C) b, alg_hom_eq_of_linear_map_lem, alg_hom_eq_of_linear_map_lem, aux_lem_20762,
      aux_lem_20762, alg_hom_eq_of_linear_map_lem, hθ]
  have := LinearMap.congr_fun₂ key p q
  simpa only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
    aux_eq_lem_5166] using this

theorem aux_eq_lem_912 (p x : Fin 3 → K) : matrixDef_288 p *ᵥ x = aux_sym_1028 p x := by
  funext j
  fin_cases j <;> simp [matrixDef_288, aux_sym_1028, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem aux_eq_lem_5760 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (aux_sym_1028 p q) = aux_sym_1028 (θ p) (θ q))
    (q : Fin 3 → K) : matrixDef_288 (matrixLinearMapAlgHomDef θ *ᵥ q) * matrixLinearMapAlgHomDef θ = matrixLinearMapAlgHomDef θ * matrixDef_288 q := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, aux_eq_lem_912, aux_eq_lem_912, eq_of_linear_map_lem_43 θ hθ]

theorem eq_of_matrix_lem_382 (δ : Derivation C K K) (X Y : Matrix (Fin 3) (Fin 3) K) :
    (X * Y).map δ = X.map δ * Y + X * Y.map δ := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem eq_zero_of_derivation_linear_map_lem (δ : Derivation C K K) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) :
    (matrixLinearMapAlgHomDef (K := K) θ).map δ = 0 := by
  ext a b
  simp [matrixLinearMapAlgHomDef]

theorem matrix_eq_zero_of_derivation_lem (δ : Derivation C K K) : (1 : Matrix (Fin 3) (Fin 3) K).map δ = 0 := by
  ext a b
  by_cases h : a = b <;> simp [h]

noncomputable def matrixLinearMapDef_18 {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (t s r : ι → K) (i k : ι) :
    Matrix (Fin 3) (Fin 3) K :=
  matrixDef_136 (t k) (s k) (r k) * matrixLinearMapAlgHomDef θ * (matrixDef_136 (t i) (s i) (r i))⁻¹

theorem of_derivation_submodule_lem_3 (h_step_16821 : detDef_23) (h_step_28678 : derivationDef_45) {ι : Type} [Fintype ι] {t l s r : ι → K}
    {aux_sym_9779 : Set (Derivation C K K)} (hs : Std C K ι t l s r aux_sym_9779)
    (hU : submoduleDef_11 C t l s r = Submodule.span K (aux_sym_240 C K ι '' (aux_sym_48 C t l s r : Set (ι → Fin 3 → C))))
    (i k : ι) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (aux_sym_1028 p q) = aux_sym_1028 (θ p) (θ q))
    (h_step_46573 : ∀ u ∈ aux_sym_48 C t l s r, u k = θ (u i)) (δ : Derivation C K K) :
    (matrixLinearMapDef_18 θ t s r i k).map δ =
      δ (l k) • (aux_sym_8266.M.aux_sym_10372 (l k) * matrixLinearMapDef_18 θ t s r i k) - δ (l i) • (matrixLinearMapDef_18 θ t s r i k * aux_sym_8266.M.aux_sym_10372 (l i)) := by
  have aux_sym_9303 : ∀ v ∈ submoduleDef_11 C t l s r, v k = matrixLinearMapAlgHomDef θ *ᵥ v i := by
    intro v aux_sym_6589
    rw [hU] at aux_sym_6589
    induction aux_sym_6589 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      show (fun j => algebraMap C K (u k j)) = matrixLinearMapAlgHomDef θ *ᵥ (fun j => algebraMap C K (u i j))
      rw [h_step_46573 u hu, alg_hom_eq_of_linear_map_lem]
    | zero => simp
    | add x y _ _ hx hy => rw [Pi.add_apply, Pi.add_apply, hx, hy, Matrix.mulVec_add]
    | smul a x _ hx => rw [Pi.smul_apply, Pi.smul_apply, hx, Matrix.mulVec_smul]
  have h_step_47975 : omega (t k) (l k) (s k) (r k) δ = matrixLinearMapAlgHomDef θ *ᵥ omega (t i) (l i) (s i) (r i) δ :=
    aux_sym_9303 _ (Submodule.subset_span ⟨δ, rfl⟩)
  have aux_sym_6395 : IsUnit (matrixDef_136 (t i) (s i) (r i)).det := by
    rw [h_step_16821 K (t i) (s i) (r i) (hs.aux_sym_3038 i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hMN := Matrix.mul_nonsing_inv _ aux_sym_6395
  have hNM := Matrix.nonsing_inv_mul _ aux_sym_6395
  set Mi := matrixDef_136 (t i) (s i) (r i) with h_step_27188
  set aux_sym_7954 := matrixDef_136 (t k) (s k) (r k) with hMk
  set aux_sym_6224 := Mi⁻¹ with h_step_25440
  set aux_sym_4578 := matrixLinearMapAlgHomDef (K := K) θ with h_step_6216
  have h_step_3918 : aux_sym_6224.map δ = -(aux_sym_6224 * (Mi.map δ * aux_sym_6224)) := by
    have e := eq_of_matrix_lem_382 δ Mi aux_sym_6224
    rw [hMN, matrix_eq_zero_of_derivation_lem] at e
    have e2 : aux_sym_6224 * (Mi.map δ * aux_sym_6224 + Mi * aux_sym_6224.map δ) = 0 := by rw [← e, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc aux_sym_6224 Mi, hNM, Matrix.one_mul] at e2
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact e2
  have hi := h_step_28678 C K (t i) (l i) (s i) (r i) δ (hs.aux_sym_3038 i) (hs.fld_2831 i) (hs.fld_1668 i)
  have hk := h_step_28678 C K (t k) (l k) (s k) (r k) δ (hs.aux_sym_3038 k) (hs.fld_2831 k) (hs.fld_1668 k)
  rw [h_step_47975] at hk
  rw [← h_step_27188] at hi
  rw [← hMk] at hk
  have hcomm := aux_eq_lem_5760 θ hθ (omega (t i) (l i) (s i) (r i) δ)
  have hcomm' : ∀ X : Matrix (Fin 3) (Fin 3) K,
      matrixDef_288 (aux_sym_4578 *ᵥ omega (t i) (l i) (s i) (r i) δ) * (aux_sym_4578 * X) =
        aux_sym_4578 * (matrixDef_288 (omega (t i) (l i) (s i) (r i) δ) * X) := by
    intro X; rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have h_step_8481 : ∀ X : Matrix (Fin 3) (Fin 3) K, aux_sym_6224 * (Mi * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hNM, Matrix.one_mul]
  show (aux_sym_7954 * aux_sym_4578 * aux_sym_6224).map δ = δ (l k) • (aux_sym_8266.M.aux_sym_10372 (l k) * (aux_sym_7954 * aux_sym_4578 * aux_sym_6224)) -
    δ (l i) • (aux_sym_7954 * aux_sym_4578 * aux_sym_6224 * aux_sym_8266.M.aux_sym_10372 (l i))
  rw [eq_of_matrix_lem_382, eq_of_matrix_lem_382, eq_zero_of_derivation_linear_map_lem, h_step_3918, hk, hi]
  simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_neg, hcomm', h_step_8481, hMN, Matrix.mul_one]
  abel

end h_step_42835

end IntermediateFieldDerivationNs49

end aux_sym_2662.S

namespace aux_sym_2662.S

namespace IntermediateFieldDerivationNs49

section h_step_43427

open Matrix

theorem intermediate_field_lem_42 {C L K : Type} [Field C] [Field L] [Field K] [Algebra C L] [Algebra C K]
    [Algebra L K] [IsScalarTower C L K] (h : (⊤ : IntermediateField C K).FG) :
    (⊤ : IntermediateField L K).FG := by
  haveI : Algebra.EssFiniteType C K := IntermediateField.fg_top_iff.mp h
  haveI : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp C L K
  exact IntermediateField.fg_top L K

theorem of_intermediate_field_lem_55 {L K : Type} [Field L] [Field K] [Algebra L K]
    (hfg : (⊤ : IntermediateField L K).FG) (halg : Algebra.IsAlgebraic L K) : Module.Finite L K := by
  obtain ⟨T, hT⟩ := hfg
  haveI : FiniteDimensional L (IntermediateField.adjoin L (T : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq hT).trans IntermediateField.topEquiv).toLinearEquiv

theorem of_intermediate_field_lem_57 {C K : Type} [Field C] [Field K] [Algebra C K] {aux_sym_10288 : IntermediateField C K}
    (aux_sym_10280 : IntermediateField C K) (L' : IntermediateField aux_sym_10288 K) (hle : ∀ y ∈ aux_sym_10280, y ∈ L')
    [Algebra.IsAlgebraic aux_sym_10280 K] : Algebra.IsAlgebraic L' K := by
  let f : aux_sym_10280 →+* L' :=
    { toFun := fun y => ⟨y.1, hle y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  letI : Algebra aux_sym_10280 L' := f.toAlgebra
  haveI : IsScalarTower aux_sym_10280 L' K := IsScalarTower.of_algebraMap_eq fun y => rfl
  exact Algebra.IsAlgebraic.extendScalars (R := aux_sym_10280)
    (fun a b hab => Subtype.ext (congrArg Subtype.val hab :))

theorem intermediate_field_subset_lem {C K : Type} [Field C] [Field K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) :
    ∃ aux_sym_10288 : IntermediateField C K, A \ {x} ⊆ aux_sym_10288 ∧ Transcendental aux_sym_10288 x ∧
      Module.Finite (IntermediateField.adjoin aux_sym_10288 {x}) K ∧ (⊤ : IntermediateField aux_sym_10288 K).FG := by
  obtain ⟨B, hAB, hB⟩ := exists_isTranscendenceBasis_superset hA
  have hxB : x ∈ B := hAB hx
  refine ⟨IntermediateField.adjoin C (B \ {x}), ?_, ?_, ?_, intermediate_field_lem_42 hfg⟩
  · exact fun y hy => IntermediateField.subset_adjoin C _ ⟨hAB hy.1, hy.2⟩
  · rw [IntermediateField.transcendental_adjoin_iff]
    have h1 := hB.1.transcendental_adjoin (s := {b : B | b.1 ≠ x}) (i := ⟨x, hxB⟩) (by simp)
    have h_step_10179 : (Subtype.val '' {b : B | b.1 ≠ x} : Set K) = B \ {x} := by
      ext y
      constructor
      · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩
      · rintro ⟨h_step_17361, hyx⟩; exact ⟨⟨y, h_step_17361⟩, hyx, rfl⟩
    rw [h_step_10179] at h1
    exact h1
  · set aux_sym_10288 := IntermediateField.adjoin C (B \ {x})
    set L' := IntermediateField.adjoin aux_sym_10288 ({x} : Set K)
    haveI : Algebra.IsAlgebraic (IntermediateField.adjoin C B) K := by
      have := hB.isAlgebraic_field
      rwa [Subtype.range_coe] at this
    have hle : ∀ y ∈ IntermediateField.adjoin C B, y ∈ L' := by
      intro y hy
      have : y ∈ L'.restrictScalars C := by
        rw [IntermediateField.adjoin_adjoin_left]
        exact IntermediateField.adjoin.mono C _ _ (Set.subset_sdiff_union _ _) hy
      exact this
    haveI := of_intermediate_field_lem_57 (IntermediateField.adjoin C B) L' hle
    exact of_intermediate_field_lem_55 (intermediate_field_lem_42 (L := L') (intermediate_field_lem_42 (L := aux_sym_10288) hfg)) inferInstance

theorem aux_lem_9410 (h_step_55372 : intermediateFieldDerivationDef_6) {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ (aux_sym_10288 : IntermediateField C K) (_ : CharZero aux_sym_10288) (aux_sym_4684 : Derivation aux_sym_10288 K K),
      (∀ y ∈ A, y ≠ x → aux_sym_4684 y = 0) ∧ aux_sym_4684 x = 1 ∧ aux_sym_8266.M.AuxNs1802 x aux_sym_4684 x := by
  obtain ⟨aux_sym_10288, hsub, aux_sym_6778, hfin, hfg'⟩ := intermediate_field_subset_lem hfg A hA x hx
  haveI hcz : CharZero aux_sym_10288 :=
    ⟨fun a b hab => Nat.cast_injective (R := K) (by simpa using congrArg Subtype.val hab)⟩
  obtain ⟨aux_sym_4684, h_step_12493⟩ := h_step_55372 aux_sym_10288 K hfg' x aux_sym_6778
  refine ⟨aux_sym_10288, hcz, aux_sym_4684, fun y hy hyx => ?_, h_step_12493, aux_sym_6778, hfin, by rw [h_step_12493]; exact one_ne_zero, h0, h1⟩
  have hyk : y ∈ aux_sym_10288 := hsub ⟨hy, hyx⟩
  have := aux_sym_4684.map_algebraMap ⟨y, hyk⟩
  simpa using this

theorem aux_le_lem_6041 {C K : Type} [Field C] [Field K] [Algebra C K] (a b : K)
    (h : a ≠ b → ¬ AlgebraicIndepOn C id ({a, b} : Set K)) : aux_sym_332 C ({a, b} : Set K) ≤ 1 := by
  by_cases hab : a = b
  · subst hab
    rw [Set.pair_eq_singleton]
    exact (Matroid.eRk_le_encard _ _).trans (by simp)
  · have hfin : ({a, b} : Set K).Finite := Set.toFinite _
    have hni : ¬ (AlgebraicIndependent.matroid C K).Indep {a, b} := h hab
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite hfin, Set.encard_pair hab] at hni
    have hle : aux_sym_332 C ({a, b} : Set K) ≤ 2 :=
      (Matroid.eRk_le_encard _ _).trans_eq (Set.encard_pair hab)
    have hlt : aux_sym_332 C ({a, b} : Set K) < 2 := lt_of_le_of_ne hle hni
    rwa [← one_add_one_eq_two, ENat.lt_add_one_iff ENat.one_ne_top] at hlt

end h_step_43427

end IntermediateFieldDerivationNs49

end aux_sym_2662.S

namespace aux_sym_2662.S

namespace IntermediateFieldDerivationNs49

section h_step_29576

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem aux_eq_lem_16294 (t s r : K) (y : Fin 3 → K) :
    (matrixDef_136 t s r *ᵥ y) 0 = (y 0 + t * y 1 + t ^ 2 * y 2) / s := by
  simp [matrixDef_136, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem of_linear_map_lem_7 (h_step_16821 : detDef_23) (h_step_37123 : auxDef_11308) {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C))
    (t s r : ι → K) (i k : ι) (hsi : s i ≠ 0) :
    matrixLinearMapDef_18 θ t s r i k 0 2 =
      (s i)⁻¹ * (matrixDef_136 (t k) (s k) (r k) *ᵥ (matrixLinearMapAlgHomDef θ *ᵥ ![t i ^ 2, -2 * t i, 1])) 0 := by
  have aux_sym_6395 : IsUnit (matrixDef_136 (t i) (s i) (r i)).det := by
    rw [h_step_16821 K (t i) (s i) (r i) hsi]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hNM := Matrix.nonsing_inv_mul _ aux_sym_6395
  have hw := h_step_37123 K (t i) (s i) (r i) hsi
  have hN : (matrixDef_136 (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, 1] = (s i)⁻¹ • ![t i ^ 2, -2 * t i, 1] := by
    have h1 : (matrixDef_136 (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, s i] = ![t i ^ 2, -2 * t i, 1] := by
      rw [← hw]
      unfold matrixDef_140
      rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    have aux_sym_7858 : (![0, 0, 1] : Fin 3 → K) = (s i)⁻¹ • ![0, 0, s i] := by
      funext j; fin_cases j <;> simp [hsi]
    rw [aux_sym_7858, Matrix.mulVec_smul, h1]
  have hcol : matrixLinearMapDef_18 θ t s r i k 0 2 = (matrixLinearMapDef_18 θ t s r i k *ᵥ ![0, 0, 1]) 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hcol, matrixLinearMapDef_18, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem aux_ne_zero_lem_403 : (Pi.single 0 (1 : C) : Fin 3 → C) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

theorem linear_map_eq_lem_47 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (j : Fin 3) :
    LinearMap.toMatrix' θ.toLinearMap j 0 = θ (Pi.single 0 (1 : C) : Fin 3 → C) j := by
  rw [LinearMap.toMatrix'_apply]
  rfl

theorem of_linear_map_lem_4 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (aux_sym_1530 aux_sym_4982 : K) (aux_sym_3163 : Transcendental C aux_sym_4982)
    (aux_sym_8036 : aux_sym_1530 ≠ aux_sym_4982)
    (hrel : (matrixLinearMapAlgHomDef θ *ᵥ ![aux_sym_1530 ^ 2, -2 * aux_sym_1530, 1]) 0 + aux_sym_4982 * (matrixLinearMapAlgHomDef θ *ᵥ ![aux_sym_1530 ^ 2, -2 * aux_sym_1530, 1]) 1 +
      aux_sym_4982 ^ 2 * (matrixLinearMapAlgHomDef θ *ᵥ ![aux_sym_1530 ^ 2, -2 * aux_sym_1530, 1]) 2 = 0) :
    ¬ AlgebraicIndepOn C id ({aux_sym_1530, aux_sym_4982} : Set K) := by
  intro hind
  have hnot : aux_sym_1530 ∉ ({aux_sym_4982} : Set K) := aux_sym_8036
  obtain ⟨_, aux_sym_6778⟩ := (AlgebraicIndepOn.insert_iff hnot).mp hind
  rw [Set.image_id] at aux_sym_6778
  let φ : Fin 3 → K := fun a => matrixLinearMapAlgHomDef θ 0 a + aux_sym_4982 * matrixLinearMapAlgHomDef θ 1 a + aux_sym_4982 ^ 2 * matrixLinearMapAlgHomDef θ 2 a
  have hmem : ∀ (j a : Fin 3), matrixLinearMapAlgHomDef (K := K) θ j a ∈ Algebra.adjoin C ({aux_sym_4982} : Set K) :=
    fun j a => Subalgebra.algebraMap_mem _ _
  have h_step_21235 : aux_sym_4982 ∈ Algebra.adjoin C ({aux_sym_4982} : Set K) := Algebra.subset_adjoin rfl
  have h_step_51011 : ∀ a, φ a ∈ Algebra.adjoin C ({aux_sym_4982} : Set K) := fun a =>
    add_mem (add_mem (hmem 0 a) (mul_mem h_step_21235 (hmem 1 a))) (mul_mem (pow_mem h_step_21235 2) (hmem 2 a))
  have h_step_49645 : φ 0 * aux_sym_1530 ^ 2 + (-2 * φ 1) * aux_sym_1530 + φ 2 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hrel
    simp only [φ]
    linear_combination hrel
  let b : Fin 3 → K := ![φ 0, -(φ 1 + φ 1), φ 2]
  have h_step_33701 : ∀ j, b j ∈ Algebra.adjoin C ({aux_sym_4982} : Set K) := by
    intro j
    fin_cases j
    · exact h_step_51011 0
    · exact neg_mem (add_mem (h_step_51011 1) (h_step_51011 1))
    · exact h_step_51011 2
  let a : Fin 3 → Algebra.adjoin C ({aux_sym_4982} : Set K) := fun j => ⟨b j, h_step_33701 j⟩
  let p : Polynomial (Algebra.adjoin C ({aux_sym_4982} : Set K)) :=
    Polynomial.C (a 0) * Polynomial.X ^ 2 + Polynomial.C (a 1) * Polynomial.X +
      Polynomial.C (a 2)
  have hp2 : p.coeff 2 = a 0 := by
    simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have ha0 : a 0 ≠ 0 := by
    intro h0
    have h_step_1004 : φ 0 = 0 := congrArg Subtype.val h0
    set Θ := LinearMap.toMatrix' θ.toLinearMap with hΘ
    let q : Polynomial C := Polynomial.C (Θ 0 0) + Polynomial.C (Θ 1 0) * Polynomial.X +
      Polynomial.C (Θ 2 0) * Polynomial.X ^ 2
    have hq : Polynomial.aeval aux_sym_4982 q = φ 0 := by
      simp [q, φ, matrixLinearMapAlgHomDef, hΘ]
      ring
    have aux_sym_2439 : q = 0 := by
      by_contra aux_sym_2439
      exact aux_sym_3163 ⟨q, aux_sym_2439, hq.trans h_step_1004⟩
    have c0 : Θ 0 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 0) aux_sym_2439
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c1 : Θ 1 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 1) aux_sym_2439
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c2 : Θ 2 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 2) aux_sym_2439
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    apply aux_ne_zero_lem_403 (C := C)
    apply θ.injective
    rw [map_zero]
    funext j
    fin_cases j
    · rw [← linear_map_eq_lem_47]; exact c0
    · rw [← linear_map_eq_lem_47]; exact c1
    · rw [← linear_map_eq_lem_47]; exact c2
  have hp0 : p ≠ 0 := fun h => ha0 (by rw [← hp2, h, Polynomial.coeff_zero])
  have heval : Polynomial.aeval aux_sym_1530 p = 0 := by
    simp only [p, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      Subalgebra.algebraMap_eq]
    change φ 0 * aux_sym_1530 ^ 2 + -(φ 1 + φ 1) * aux_sym_1530 + φ 2 = 0
    linear_combination h_step_49645
  exact aux_sym_6778 ⟨p, hp0, heval⟩

theorem ne_zero_of_linear_map_lem_5 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : matrixLinearMapAlgHomDef (K := K) θ ≠ 0 := by
  intro h
  have e := alg_hom_eq_of_linear_map_lem (K := K) θ (Pi.single 0 (1 : C) : Fin 3 → C)
  rw [h, Matrix.zero_mulVec] at e
  apply aux_ne_zero_lem_403 (C := C)
  apply θ.injective
  rw [map_zero]
  funext j
  have := congrFun e j
  simp only [Pi.zero_apply] at this
  exact (algebraMap C K).injective (by rw [← this, Pi.zero_apply, map_zero])

end h_step_29576

end IntermediateFieldDerivationNs49

open IntermediateFieldDerivationNs49 Matrix in
theorem aux_lem_1178 (h_step_55372 : intermediateFieldDerivationDef_6) (h_step_16821 : detDef_23) (h_step_37123 : auxDef_11308) (h_step_28678 : derivationDef_45) : aux_sym_6087 := by
  intro C K _ _ _ _ _ _ ι _ t l s r aux_sym_9779 hs hU i k _ θ hθ h_step_46573
  classical
  have aux_sym_2511 := of_derivation_submodule_lem_3 h_step_16821 h_step_28678 hs hU i k θ hθ h_step_46573
  have h_step_12172 : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.fld_2395 i)
  constructor
  · apply aux_le_lem_6041
    intro htne hind
    obtain ⟨aux_sym_10288, _, aux_sym_4684, _, _, h_step_10179⟩ :=
      aux_lem_9410 h_step_55372 hs.fg {l i} h_step_12172 (l i) rfl (hs.fld_2831 i) (hs.fld_1668 i)
    have hM2 := aux_sym_8266.M.aux_lem_30737 aux_sym_10288 K (l i) aux_sym_4684 (l i) (l k) h_step_10179 (hs.fld_2831 k) (hs.fld_1668 k)
      (matrixLinearMapDef_18 θ t s r i k) (aux_sym_2511 (aux_sym_4684.restrictScalars C))
    rw [of_linear_map_lem_7 h_step_16821 h_step_37123 θ t s r i k (hs.aux_sym_3038 i), aux_eq_lem_16294] at hM2
    have hrel := (mul_eq_zero.mp hM2).resolve_left (inv_ne_zero (hs.aux_sym_3038 i))
    have h_step_49645 := (div_eq_zero_iff.mp hrel).resolve_right (hs.aux_sym_3038 k)
    exact of_linear_map_lem_4 θ (t i) (t k) (hs.fld_2667 k) htne h_step_49645 hind
  · apply aux_le_lem_6041
    intro h_step_27666 hind
    obtain ⟨aux_sym_10288, _, aux_sym_4684, h_step_12634, h_step_40603, h_step_10179⟩ :=
      aux_lem_9410 h_step_55372 hs.fg {l i, l k} hind (l k) (by simp) (hs.fld_2831 k) (hs.fld_1668 k)
    have hli : aux_sym_4684 (l i) = 0 := h_step_12634 (l i) (by simp) h_step_27666
    have hE := aux_sym_2511 (aux_sym_4684.restrictScalars C)
    simp only [Derivation.restrictScalars_apply, hli, h_step_40603, zero_smul, sub_zero, one_smul,
      Derivation.coe_restrictScalars] at hE
    have hMk : IsUnit (matrixDef_136 (t k) (s k) (r k)).det := by
      rw [h_step_16821 K (t k) (s k) (r k) (hs.aux_sym_3038 k)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    have h_step_27188 : IsUnit (matrixDef_136 (t i) (s i) (r i)).det := by
      rw [h_step_16821 K (t i) (s i) (r i) (hs.aux_sym_3038 i)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    obtain ⟨c, hc⟩ : ∃ c, (fun a => matrixLinearMapDef_18 θ t s r i k a c) ≠ 0 := by
      by_contra aux_sym_3246
      push_neg at aux_sym_3246
      have h_step_20187 : matrixLinearMapDef_18 θ t s r i k = 0 := by
        ext a c
        exact congrFun (aux_sym_3246 c) a
      apply ne_zero_of_linear_map_lem_5 (K := K) θ
      have e : (matrixDef_136 (t k) (s k) (r k))⁻¹ * matrixLinearMapDef_18 θ t s r i k * matrixDef_136 (t i) (s i) (r i) =
          matrixLinearMapAlgHomDef θ := by
        rw [matrixLinearMapDef_18, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMk,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_step_27188, Matrix.mul_one]
      rw [← e, h_step_20187, Matrix.mul_zero, Matrix.zero_mul]
    apply aux_sym_8266.M.aux_lem_11475 aux_sym_10288 K (l k) aux_sym_4684 (l k) h_step_10179 _ hc
    apply Matrix.det_eq_zero_of_column_eq_zero 1
    intro a
    have e := congrFun (congrFun hE a) c
    simp only [Matrix.map_apply] at e
    show aux_sym_4684 (matrixLinearMapDef_18 θ t s r i k a c) -
      aux_sym_4684 (l k) * (aux_sym_8266.M.aux_sym_10372 (l k) *ᵥ fun a => matrixLinearMapDef_18 θ t s r i k a c) a = 0
    rw [e, h_step_40603, one_mul, Matrix.mul_apply]
    simp [Matrix.mulVec, dotProduct]

end aux_sym_2662.S

namespace aux_sym_2662.S

namespace IntermediateFieldDerivationNs49

section aux_sym_7618

open Matrix

theorem aux_eq_zero_lem_1250 {R : Type} [CommRing R] (p : Fin 3 → R) : aux_sym_1028 p p = 0 := by
  funext j; fin_cases j <;> simp [aux_sym_1028] <;> ring

theorem aux_eq_lem_951 {R : Type} [CommRing R] (a b c d : R) (x y : Fin 3 → R) :
    aux_sym_1028 (a • x + b • y) (c • x + d • y) = (a * d - b * c) • aux_sym_1028 x y := by
  funext j; fin_cases j <;> simp [aux_sym_1028] <;> ring

theorem aux_eq_lem_7551 {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : aux_sym_1028 (c • p) q = c • aux_sym_1028 p q := by
  funext j; fin_cases j <;> simp [aux_sym_1028] <;> ring

theorem aux_eq_lem_8551 {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : aux_sym_1028 p (c • q) = c • aux_sym_1028 p q := by
  funext j; fin_cases j <;> simp [aux_sym_1028] <;> ring

theorem ne_zero_of_submodule_lem {C : Type} [Field C] (P : Submodule C (Fin 3 → C)) (hP : P ≠ ⊤)
    (h_step_42392 : ∀ p ∈ P, ∀ p' ∈ P, aux_sym_1028 p p' ∈ P) :
    ∃ q : Fin 3 → C, q ≠ 0 ∧ ∀ p ∈ P, ∃ c : C, aux_sym_1028 p q = c • q := by
  classical
  by_cases hab : ∀ p ∈ P, ∀ p' ∈ P, aux_sym_1028 p p' = 0
  · by_cases h0 : P = ⊥
    · refine ⟨Pi.single 0 1, fun h => by simpa using congrFun h 0, fun p hp => ⟨0, ?_⟩⟩
      rw [h0, Submodule.mem_bot] at hp
      subst hp
      funext j; fin_cases j <;> simp [aux_sym_1028]
    · obtain ⟨q, hq, aux_sym_2439⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      exact ⟨q, aux_sym_2439, fun p hp => ⟨0, by rw [hab p hp q hq, zero_smul]⟩⟩
  · push_neg at hab
    obtain ⟨p1, hp1, p2, hp2, hq⟩ := hab
    have hli : LinearIndependent C ![p1, p2] := by
      rw [LinearIndependent.pair_iff]
      intro a b h_step_6154
      by_contra aux_sym_8036
      apply hq
      rcases not_and_or.mp aux_sym_8036 with ha | hb
      · have e : p1 = (-(b / a)) • p2 := by
          have : a • p1 = -(b • p2) := eq_neg_of_add_eq_zero_left h_step_6154
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ ha, one_smul]
        rw [e, aux_eq_lem_7551, aux_eq_zero_lem_1250, smul_zero]
      · have e : p2 = (-(a / b)) • p1 := by
          have : b • p2 = -(a • p1) := eq_neg_of_add_eq_zero_right h_step_6154
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ hb, one_smul]
        rw [e, aux_eq_lem_8551, aux_eq_zero_lem_1250, smul_zero]
    have hle : Submodule.span C (Set.range ![p1, p2]) ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact hp1
      · exact hp2
    have hfr : Module.finrank C (Submodule.span C (Set.range ![p1, p2])) = 2 := by
      rw [finrank_span_eq_card hli]; simp
    have hlt : Module.finrank C P < 3 := by
      have := Submodule.finrank_lt hP
      simpa using this
    have heq : Submodule.span C (Set.range ![p1, p2]) = P :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hmem : ∀ p ∈ P, ∃ a b : C, p = a • p1 + b • p2 := by
      intro p hp
      rw [← heq, Submodule.mem_span_range_iff_exists_fun] at hp
      obtain ⟨c, hc⟩ := hp
      refine ⟨c 0, c 1, ?_⟩
      rw [← hc, Fin.sum_univ_two]
      rfl
    obtain ⟨c, d, hcd⟩ := hmem _ (h_step_42392 p1 hp1 p2 hp2)
    refine ⟨aux_sym_1028 p1 p2, hq, fun p hp => ?_⟩
    obtain ⟨a, b, hab⟩ := hmem p hp
    refine ⟨a * d - b * c, ?_⟩
    conv_lhs => rw [hab, hcd]
    rw [aux_eq_lem_951]

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem alg_hom_of_derivation_matrix_lem (δ : Derivation C K K) (M : Matrix (Fin 3) (Fin 3) K) (q : Fin 3 → C) :
    (fun a => δ ((M *ᵥ fun j => algebraMap C K (q j)) a)) =
      M.map δ *ᵥ fun j => algebraMap C K (q j) := by
  funext a
  simp [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, mul_comm]

end aux_sym_7618

end IntermediateFieldDerivationNs49

open IntermediateFieldDerivationNs49 Matrix in
theorem aux_lem_1826 (h_step_55372 : intermediateFieldDerivationDef_6) (h_step_16821 : detDef_23) (h_step_28678 : derivationDef_45) (h_step_40515 : derivationDef_125) : aux_sym_7618 := by
  intro C K _ _ _ _ _ _ ι _ t l s r aux_sym_9779 hs hU i q
  classical
  by_contra hno
  push_neg at hno
  set P := (aux_sym_48 C t l s r).map (LinearMap.proj i)
  have hP : P ≠ ⊤ := by
    intro htop
    have : q ∈ P := by rw [htop]; trivial
    obtain ⟨h, hh, hhi⟩ := Submodule.mem_map.mp this
    exact hno h hh hhi
  have h_step_13570 : ∀ p ∈ P, ∀ p' ∈ P, aux_sym_1028 p p' ∈ P := by
    intro p hp p' hp'
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hp
    obtain ⟨v, aux_sym_6589, rfl⟩ := Submodule.mem_map.mp hp'
    exact Submodule.mem_map.mpr ⟨auxDef_6151 u v, h_step_40515 C K ι t l s r aux_sym_9779 hs u hu v aux_sym_6589, rfl⟩
  obtain ⟨q0, aux_sym_2439, hnorm⟩ := ne_zero_of_submodule_lem P hP h_step_13570
  set Q : Fin 3 → K := fun j => algebraMap C K (q0 j) with hQ
  have aux_sym_9549 : ∀ v ∈ submoduleDef_11 C t l s r, ∃ c : K, aux_sym_1028 (v i) Q = c • Q := by
    intro v aux_sym_6589
    rw [hU] at aux_sym_6589
    induction aux_sym_6589 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hnorm (u i) (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
      refine ⟨algebraMap C K c, ?_⟩
      show aux_sym_1028 (fun j => algebraMap C K (u i j)) Q = _
      rw [hQ, aux_lem_20762, hc]
      funext j
      simp
    | zero => exact ⟨0, by rw [Pi.zero_apply, aux_eq_zero_lem_1668, zero_smul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c1, h1⟩ := hx
      obtain ⟨c2, h2⟩ := hy
      exact ⟨c1 + c2, by rw [Pi.add_apply, aux_eq_lem_11847, h1, h2, add_smul]⟩
    | smul a x _ hx =>
      obtain ⟨c1, h1⟩ := hx
      exact ⟨a * c1, by rw [Pi.smul_apply, aux_eq_lem_3738, h1, smul_smul]⟩
  have h_step_12172 : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.fld_2395 i)
  obtain ⟨aux_sym_10288, _, aux_sym_4684, _, h_step_40603, h_step_10179⟩ :=
    aux_lem_9410 h_step_55372 hs.fg {l i} h_step_12172 (l i) rfl (hs.fld_2831 i) (hs.fld_1668 i)
  set δ := aux_sym_4684.restrictScalars C
  obtain ⟨c, hc⟩ := aux_sym_9549 (derivationDef_93 t l s r δ) (Submodule.subset_span ⟨δ, rfl⟩)
  set M := matrixDef_136 (t i) (s i) (r i)
  set n := M *ᵥ Q
  have aux_sym_6395 : IsUnit M.det := by
    rw [h_step_16821 K (t i) (s i) (r i) (hs.aux_sym_3038 i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have aux_sym_1930 : n ≠ 0 := by
    intro h0
    apply aux_sym_2439
    have : Q = 0 := by
      rw [← Matrix.one_mulVec Q, ← Matrix.nonsing_inv_mul _ aux_sym_6395, ← Matrix.mulVec_mulVec]
      show M⁻¹ *ᵥ n = 0
      rw [h0, Matrix.mulVec_zero]
    funext j
    exact (algebraMap C K).injective (by rw [Pi.zero_apply, map_zero]; exact congrFun this j)
  have hdn : (fun a => aux_sym_4684 (n a)) = aux_sym_8266.M.aux_sym_10372 (l i) *ᵥ n + c • n := by
    have e1 := alg_hom_of_derivation_matrix_lem δ M q0
    have e2 := h_step_28678 C K (t i) (l i) (s i) (r i) δ (hs.aux_sym_3038 i) (hs.fld_2831 i) (hs.fld_1668 i)
    have h_step_55247 : δ (l i) = 1 := h_step_40603
    change (fun a => δ (n a)) = _
    rw [e1, e2, h_step_55247, one_smul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      aux_eq_lem_912]
    have hω : derivationDef_93 t l s r δ i = omega (t i) (l i) (s i) (r i) δ := rfl
    rw [← hω, hc, Matrix.mulVec_smul]
  have hcol : ∀ a, aux_sym_8266.M.aux_sym_3295 aux_sym_4684 (l i) n a 1 = c * aux_sym_8266.M.aux_sym_3295 aux_sym_4684 (l i) n a 0 := by
    intro a
    show aux_sym_4684 (n a) - aux_sym_4684 (l i) * (aux_sym_8266.M.aux_sym_10372 (l i) *ᵥ n) a = c * n a
    rw [congrFun hdn a, h_step_40603]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  apply aux_sym_8266.M.aux_lem_11475 aux_sym_10288 K (l i) aux_sym_4684 (l i) h_step_10179 n aux_sym_1930
  rw [Matrix.det_fin_three, hcol 0, hcol 1, hcol 2]
  ring

end aux_sym_2662.S
