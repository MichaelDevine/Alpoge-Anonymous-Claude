module
public import Proofs.WittVector.WittMvpolySubmodule5

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs27 aux_sym_5167.aux_sym_10678.AuxNs5246 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.aux_sym_10678.Core (AuxNs4661)
open Fintype (card)
open aux_sym_5167.V.AuxNs391.AuxNs4217

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def optionProdDef {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : AuxStruct4 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1) :
    AuxStruct4 K fun _ : aux_sym_264 ι r' r => m + 1 :=
  C c * X ⟨(.inr none, 0), Nat.succ_pos m⟩ ^ a *
    (∏ j, X ⟨(.inr (some j), 0), Nat.succ_pos m⟩ ^ b j) *
    rename (fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩) R₀

private lemma aux_mem_lem_1106 {ι : Type} {K : Type} [Field K] (v : aux_sym_384 fun _ : ι => m + 1)
    (aux_sym_6589 : v.1.2 = 0) (a : ℕ) :
    (X v : AuxStruct4 K fun _ : ι => m + 1) ^ a ∈ submoduleDef_45 p _ K 1 ((a : ℝ) / (p : ℝ) ^ m) := by
  rw [aux_sym_6919]
  intro s hs
  rw [X_pow_eq_monomial] at hs
  have hs' := support_monomial_subset hs
  rw [Finset.mem_singleton] at hs'
  subst hs'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change (Finsupp.weight fun w : aux_sym_384 (fun _ : ι => m + 1) => (1 : ι → ℝ) w.1.1 * aux_sym_3308 p w)
    (Finsupp.single v a) ≤ _
  erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp only [aux_sym_3308, aux_sym_6589, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

private lemma sum_prod_mem_of_finset_lem_42 {ι κ : Type} {K : Type} [Field K] (v : κ → aux_sym_384 fun _ : ι => m + 1)
    (aux_sym_6589 : ∀ j, (v j).1.2 = 0) (b : κ → ℕ) (s : Finset κ) :
    (∏ j ∈ s, (X (v j) : AuxStruct4 K fun _ : ι => m + 1) ^ b j) ∈
      submoduleDef_45 p _ K 1 (((∑ j ∈ s, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [aux_sym_6919]
    intro a ha
    simp only [Finset.prod_empty] at ha
    rw [show (1 : AuxStruct4 K fun _ : ι => m + 1) = monomial 0 1 from rfl] at ha
    have := support_monomial_subset ha
    rw [Finset.mem_singleton] at this
    subst this
    simp [aux_sym_377]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have := aux_sym_3570 (aux_mem_lem_1106 (p := p) (K := K) (v j) (aux_sym_6589 j) (b j)) ih
    have key : ((b j + ∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m =
        (b j : ℝ) / (p : ℝ) ^ m + ((∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      push_cast
      ring
    rw [key]
    exact this

private lemma aux_mem_lem_1960 {ι ζ : Type} {K : Type} [Field K] (g : ι → ζ) (hg : Function.Injective g)
    {γ : ℝ} {R : AuxStruct4 K fun _ : ι => m + 1} (hR : R ∈ submoduleDef_45 p _ K 1 γ) :
    (rename (fun v : aux_sym_384 (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      aux_sym_384 fun _ : ζ => m + 1)) R : AuxStruct4 K fun _ : ζ => m + 1) ∈ submoduleDef_45 p (fun _ : ζ => m + 1) K 1 γ := by
  classical
  have hR' := aux_sym_6919.1 hR
  refine aux_sym_6919.2 ?_
  have hinj : Function.Injective (fun v : aux_sym_384 (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      aux_sym_384 fun _ : ζ => m + 1)) := by
    rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨b, j⟩, hb⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    rw [hg h1]
  intro a ha
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ((support_rename_of_injective hinj).le ha)
  refine le_of_eq_of_le ?_ (hR' a' ha')
  simp only [aux_sym_377]
  erw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rfl

private lemma sum_mem_of_option_lem {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ)
    (b : Fin r → ℕ) (R₀ : AuxStruct4 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    {γ : ℝ} (hR : R₀ ∈ submoduleDef_45 p _ K 1 γ) :
    optionProdDef (m := m) c a b R₀ ∈ submoduleDef_45 p _ K 1 (γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  have hC : (C c : AuxStruct4 K fun _ : aux_sym_264 ι r' r => m + 1) ∈ submoduleDef_45 p _ K 1 0 := by
    rw [aux_sym_6919]
    intro s hs
    rw [C_apply] at hs
    have := support_monomial_subset hs
    rw [Finset.mem_singleton] at this
    subst this
    simp [aux_sym_377]
  have h1 := aux_sym_3570 (aux_sym_3570 (aux_sym_3570 hC (aux_mem_lem_1106 (p := p) (K := K)
    (⟨(.inr none, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : aux_sym_264 ι r' r => m + 1) rfl a))
    (sum_prod_mem_of_finset_lem_42 (p := p) (K := K) (fun j => (⟨(.inr (some j), 0), Nat.succ_pos m⟩ :
      aux_sym_384 fun _ : aux_sym_264 ι r' r => m + 1)) (fun _ => rfl) b Finset.univ))
    (aux_mem_lem_1960 (p := p) (K := K) Sum.inl Sum.inl_injective hR)
  have key : γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m =
      0 + (a : ℝ) / (p : ℝ) ^ m + ((∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m + γ := by
    push_cast
    ring
  rw [key]
  exact h1

omit [Fact p.Prime] in
private lemma alg_hom_coeff_eq_of_option_lem {ι : Type} {r' r : ℕ} {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : AuxStruct4 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    (z : aux_sym_3628 p (aux_sym_264 ι r' r) S) :
    ev K _ z (optionProdDef (m := m) c a b R₀) = algebraMap K S c * (z (.inr none)).coeff 0 ^ a *
      (∏ j, (z (.inr (some j))).coeff 0 ^ b j) * ev K _ (fun v => z (.inl v)) R₀ := by
  unfold optionProdDef
  rw [map_mul, map_mul, map_mul, map_pow, map_prod]
  congr 1
  · congr 1
    · congr 1
      · exact (ev K _ z).commutes c
      · congr 1
        exact aux_sym_4249.AuxNs4096.aux_sym_9450.aux_lem_23598 z _
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
      congr 1
      exact aux_sym_4249.AuxNs4096.aux_sym_9450.aux_lem_23598 z _
  · exact aeval_rename _ _ _

private lemma aux_lem_15830 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ}
    {R : AuxStruct4 K dep} (h : R ∈ submoduleDef_45 p dep K ω γ) (hγ : γ ≤ γ') : R ∈ submoduleDef_45 p dep K ω γ' := by
  rw [aux_sym_6919] at h ⊢
  exact fun a ha => (h a ha).trans hγ

private lemma aux_eq_lem_7168 {F : Type} [Field F] {aux_sym_10369 b U E h_step_31356 n1 aux_sym_6544 aux_sym_1186 X aux_sym_918 aux_sym_3199 aux_sym_7320 aux_sym_9292 aux_sym_3340 : F}
    (hR : U * (aux_sym_3340 * aux_sym_10369) = X * aux_sym_9292) (hMp : aux_sym_3340 * aux_sym_7320 = E * aux_sym_6544) (h_step_10804 : E * h_step_31356 = 1)
    (h12 : n1 * aux_sym_6544 = aux_sym_1186) (hP : aux_sym_918 * aux_sym_3199 = aux_sym_7320) (hβ : b * aux_sym_1186 * U = X * aux_sym_3199)
    (aux_sym_8036 : U * E * aux_sym_6544 * aux_sym_3199 ≠ 0) : aux_sym_10369 = b * (h_step_31356 * n1 * aux_sym_918 * aux_sym_9292) := by
  apply mul_left_cancel₀ aux_sym_8036
  linear_combination (-(U * aux_sym_3199 * aux_sym_10369)) * hMp + (aux_sym_3199 * aux_sym_7320) * hR -
    (U * aux_sym_6544 * n1 * aux_sym_918 * aux_sym_3199 * b * aux_sym_9292) * h_step_10804 - (U * b * aux_sym_9292 * aux_sym_918 * aux_sym_3199) * h12 -
    (U * b * aux_sym_9292 * aux_sym_1186) * hP - (aux_sym_7320 * aux_sym_9292) * hβ

end Section

private lemma sum_eq_lem_246 {ι F : Type} [Fintype ι] [Field F] (X E P : F) (f g : ι → F) :
    ∑ i, X * f i * (E * g i / P) = X * E / P * ∑ i, f i * g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem aux_lem_1907 : auxDef_3950 := by
  intro hInv hNO h_step_4223 h_step_27643 p _ m K Ω σ κ _ _ _ _ _ _ _ r' r D W l' ρ Q x A ν hQ hρ h_step_4656 hx aux_sym_8119 hν
    h_step_26873 θ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨h_step_17208, h_step_56186, h_step_37018, h_step_49029⟩ := hQ
  have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨w, hw, hP⟩ := aux_ne_zero_lem_668 x Q h_step_17208
  have hT := ne_zero_of_witt_coeff_lem hInv Q x A ν w hx hw aux_sym_8119 h_step_26873 hP
  set T := aux_sym_378 p m (wittCoeffDef_5 x ν) (aux_decl_365 p m w (shift p m x Q)) with h_step_53689
  obtain ⟨I, hI, h_step_36687⟩ := T.support.exists_max_image
    (fun I => toLex (fun i => aux_sym_8248 p I (finSumFinEquiv.symm i)))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hT))
  have hbound : ∀ (U : Finset (Fin r' ⊕ Fin r)) (V : Finset (σ ⊕ Fin r)),
      (∀ l k, k ∈ U → wittCoeffDef_5 x ν l k ≠ 0 → l ∈ V) →
      ∑ k ∈ U, aux_sym_8248 p I k ≤ ∑ _l ∈ V, (D + 1) * p ^ m := by
    intro U V hUV
    obtain ⟨b, hb, hle⟩ := sum_le_of_finset_lem_14 _ _ U V hUV I hI
    have hb' : b ∈ (shift p m x Q).support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      unfold aux_decl_365 at hb
      rw [coeff_weightedHomogeneousComponent] at hb
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb
    obtain ⟨c, hc, hcle⟩ := aux_le_lem_4989 x Q b hb'
    exact hle.trans (Finset.sum_le_sum fun l _ => (hcle l).trans (h_step_56186 c hc l))
  have hper : ∀ k : Fin r, aux_sym_8248 p I (.inr k) ≤ (D + 1) * p ^ m := by
    intro k
    have := hbound {.inr k} {.inr k} (by
      intro l k' hk' aux_sym_8036
      simp only [Finset.mem_singleton] at hk' ⊢
      subst hk'
      by_contra hl
      exact aux_sym_8036 (by simp [wittCoeffDef_5, hl]))
    simpa using this
  have h_step_25190 : ∑ i, aux_sym_8248 p I i ≤ θ * p ^ m := by
    have := hbound Finset.univ Finset.univ (by simp)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    calc _ ≤ _ := this
      _ = θ * p ^ m := by simp only [θ]; ring
  have htan : ∀ i a, ∑ l, (wittMvpolyRingHomDef p K x (pderiv l (ρ i))).coeff 0 *
      ((x l).coeff 0 * (ν (l, a)).coeff 0) = 0 := by
    intro i a
    rw [← hν i a]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [WittVector.mul_coeff_zero]
    ring
  have h_step_10043 := hNO p m (l' + (r - 1) * (D + 1)) K Ω σ (Fin r) (Fin r') ρ Q x
    (fun l a => (x l).coeff 0 * (ν (l, a)).coeff 0) (fun k => (x (.inr k)).coeff 0) w h_step_37018
    (fun i j _ => by rw [hρ i]) h_step_4656 htan hw I hI
  have aux_sym_8976 : ∀ j : Fin r, l' * p ^ m ≤ aux_sym_8248 p I (.inr j) := by
    intro j
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => aux_sym_8248 p I (.inr k))
      (Finset.mem_univ j)
    have h_step_12352 : ∑ k ∈ Finset.univ.erase j, aux_sym_8248 p I (.inr k) ≤ (r - 1) * ((D + 1) * p ^ m) := by
      calc _ ≤ ∑ _k ∈ Finset.univ.erase j, (D + 1) * p ^ m := Finset.sum_le_sum fun k _ => hper k
        _ = _ := by simp [Finset.card_erase_of_mem]
    have h1 : (l' + (r - 1) * (D + 1)) * p ^ m = l' * p ^ m + (r - 1) * ((D + 1) * p ^ m) := by
      ring
    omega
  have h_step_52025 : aux_sym_377 p 1 I ≤ θ := by
    rw [AuxNs4217.sum_eq_lem_677, div_le_iff₀ hpos]
    exact_mod_cast h_step_25190
  refine ⟨coeffDef_46 (p := p) (m := m) K σ r' r w Q I, card_mem_lem_2 D w Q h_step_56186 I, ?_, ?_⟩
  · rw [coeff_of_witt_lem_13]
    exact MvPolynomial.mem_support_iff.1 hI
  intro e ε N e₀ h_step_16034 he₀
  obtain ⟨R₀, hR₀, h_step_50070⟩ := h_step_27643 p m K (σ ⊕ Fin r) (Fin r' ⊕ Fin r) Q D
    (5 * W + D + 3 * ∑ l, (e l).natAbs) θ e ε N I (h_step_49029 e ε N h_step_16034) h_step_52025
  refine ⟨optionProdDef (m := m) ((e₀ : K)⁻¹ ^ (∑ i, aux_sym_8248 p I i)) (θ * p ^ m - ∑ a, aux_sym_8248 p I (.inl a))
    (fun j => aux_sym_8248 p I (.inr j) - l' * p ^ m) R₀, ?_, ?_⟩
  · refine aux_lem_15830 (sum_mem_of_option_lem _ _ _ R₀ hR₀) ?_
    have hab : θ * p ^ m - ∑ a, aux_sym_8248 p I (.inl a) + ∑ j, (aux_sym_8248 p I (.inr j) - l' * p ^ m) ≤
        2 * θ * p ^ m := by
      have h1 : ∑ j, (aux_sym_8248 p I (.inr j) - l' * p ^ m) ≤ ∑ j, aux_sym_8248 p I (.inr j) :=
        Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      have h2 : ∑ j : Fin r, aux_sym_8248 p I (.inr j) ≤ ∑ i, aux_sym_8248 p I i := by
        rw [Fintype.sum_sum_type]
        exact Nat.le_add_left _ _
      have h3 := Nat.sub_le (θ * p ^ m) (∑ a, aux_sym_8248 p I (.inl a))
      have h4 : 2 * θ * p ^ m = θ * p ^ m + θ * p ^ m := by ring
      omega
    have aux_sym_2075 : (((θ * p ^ m - ∑ a, aux_sym_8248 p I (.inl a) +
        ∑ j, (aux_sym_8248 p I (.inr j) - l' * p ^ m) : ℕ) : ℝ)) / (p : ℝ) ^ m ≤ 2 * θ := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast (hab.trans_eq (by ring))
    push_cast at aux_sym_2075 ⊢
    linarith
  intro Ω' _ _ _ _ u' t u β y π x' hu hπ ht hxu hy aux_sym_1012 hβ
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap K Ω').injective p
  have hx' : ∀ l, (x' l).coeff 0 ≠ 0 := fun l => by
    simp only [x', aux_sym_3628.map, WittVector.map_coeff]
    exact (map_ne_zero _).2 (hx l)
  have h_step_45126 : shift p m x' Q = (shift p m x Q).map (algebraMap Ω Ω') := by
    have h := aux_lem_12284 (m := m) (IsScalarTower.toAlgHom K Ω Ω') x Q
    rw [IsScalarTower.coe_toAlgHom] at h
    exact h.symm
  have hw' : AuxNs4698 p m w (shift p m x' Q) := h_step_45126 ▸ aux_lem_9703 _ hw
  have hwI := finsupp_eq_lem_116 (p := p) (m := m) (wittCoeffDef_5 x ν) w _ I hI
  have hR := h_step_50070 Ω' x' u' t u y w hx' hu ht hxu hy hw' hwI
  have hE : ((e₀ : Ω')) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff Ω' p]
    exact he₀
  obtain ⟨hA1, hA2⟩ := aux_sym_1012
  choose aux_sym_5482 h_step_2239 using hA1
  choose aux_sym_8152 h_step_9873 aux_sym_4629 h_step_26650 h_step_55993 h_step_21992 using hA2
  set E : Ω' := (e₀ : Ω') with h_step_41183
  set π₀ : Option (Fin r) → Ω' := fun o => (π o).coeff 0 with hπ₀
  let M : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → Ω' := fun b a =>
    Sum.elim (fun b' => Sum.elim (fun a' => if b' = a' then E * π₀ none else 0)
        (fun j => E * h_step_9873 j b' / π₀ (some j)) a)
      (fun i => Sum.elim (fun _ => 0) (fun j => E * aux_sym_4629 j i / π₀ (some j)) a) b
  let aux_sym_1872 : κ → Fin r' ⊕ Fin r → Ω' := fun k a =>
    Sum.elim (fun a' => E * aux_sym_5482 a' k) (fun j => E * aux_sym_8152 j k / π₀ (some j)) a
  have hcol : (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) = fun l a =>
      (∑ b, algebraMap Ω Ω' (wittCoeffDef_5 x ν l b) * M b a) +
        ∑ k, algebraMap Ω Ω' ((x l).coeff 0 * A l k) * aux_sym_1872 k a := by
    funext l a
    have h_step_40182 : (x' l).coeff 0 = algebraMap Ω Ω' ((x l).coeff 0) := by
      simp [x', aux_sym_3628.map, WittVector.map_coeff]
    rcases a with a | j
    · have h := h_step_2239 a l
      simp only at h
      have hY : (y (some l, .inl a)).coeff 0 + ↑(e l) * (y (none, .inl a)).coeff 0 / u.coeff 0 =
          E * (π₀ none * algebraMap Ω Ω' ((ν (l, a)).coeff 0) +
            ∑ k, algebraMap Ω Ω' (A l k) * aux_sym_5482 a k) := by
        rw [← h]
        field_simp
      rw [h_step_40182, hY]
      simp only [Fintype.sum_sum_type, wittCoeffDef_5, M, aux_sym_1872, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        map_mul]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    · have h := h_step_21992 j l
      simp only at h
      have h_step_33821 : π₀ (some j) ≠ 0 := hπ (some j)
      have hY : (y (some l, .inr j)).coeff 0 + ↑(e l) * (y (none, .inr j)).coeff 0 / u.coeff 0 =
          E * (∑ k, algebraMap Ω Ω' (A l k) * aux_sym_8152 j k +
            ∑ a, algebraMap Ω Ω' ((ν (l, a)).coeff 0) * h_step_9873 j a +
            Sum.elim (fun _ => 0) (aux_sym_4629 j) l) / π₀ (some j) := by
        rw [← h]
        field_simp
      rw [h_step_40182, hY]
      rcases l with s | i0
      · simp [Fintype.sum_sum_type, wittCoeffDef_5, M, aux_sym_1872]
        simp only [sum_eq_lem_246]
        ring
      · simp [Fintype.sum_sum_type, wittCoeffDef_5, M, aux_sym_1872]
        simp only [apply_ite (algebraMap Ω Ω'), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, sum_eq_lem_246]
        ring
  have aux_sym_8385 : aux_sym_378 p m (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) (aux_decl_365 p m w (shift p m x' Q)) =
      aux_sym_378 p m M (T.map (algebraMap Ω Ω')) := by
    rw [hcol, h_step_45126, ← eq_of_ring_hom_lem_446,
      hInv p m K Ω (σ ⊕ Fin r) κ (Fin r' ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw aux_sym_8119
        Ω' _ aux_sym_1872, h_step_53689, aux_eq_lem_1133, sum_eq_lem_156]
  have hM : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → M i j = 0 := by
    rintro (i | i) (j | j) h <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd] at h
    · have hij : i ≠ j := fun hij => by subst hij; exact lt_irrefl _ h
      simp [M, hij]
    · exact absurd h (by have := i.isLt; omega)
    · simp [M]
    · simp [M, h_step_55993 j i (by rw [Fin.lt_def]; omega)]
  have h_step_35581 := coeff_prod_eq_lem_4 h_step_4223 (T.map (algebraMap Ω Ω')) I M
    (fun I' h => h_step_36687 I' (MvPolynomial.support_map_subset _ _ h)) hM
  rw [aux_sym_8385, h_step_35581, MvPolynomial.coeff_map] at hR
  have h_step_45916 := congrArg (fun z : WittVector p Ω' => z.coeff 0 ^ p ^ m) hβ
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow, map_prod] at h_step_45916
  rw [coeff_of_witt_lem_13, alg_hom_coeff_eq_of_option_lem]
  simp only [WittVector.constantCoeff_apply, mul_pow, ← pow_mul] at h_step_45916
  have aux_sym_5293 : ∀ o, π₀ o ≠ 0 := hπ
  have h_step_6090 : ∑ a, aux_sym_8248 p I (.inl a) ≤ θ * p ^ m := by
    refine le_trans ?_ h_step_25190
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_right _ _
  have hMp : (∏ i, M i i ^ aux_sym_8248 p I i) * ∏ j, π₀ (some j) ^ aux_sym_8248 p I (.inr j) =
      E ^ (∑ i, aux_sym_8248 p I i) * π₀ none ^ (∑ a, aux_sym_8248 p I (.inl a)) := by
    rw [Fintype.prod_sum_type, Fintype.sum_sum_type, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∀ a : Fin r', M (.inl a) (.inl a) = E * π₀ none := fun a => by simp [M]
    have h2 : ∀ j : Fin r, M (.inr j) (.inr j) ^ aux_sym_8248 p I (.inr j) * π₀ (some j) ^ aux_sym_8248 p I (.inr j) =
        E ^ aux_sym_8248 p I (.inr j) := fun j => by
      rw [← mul_pow]
      congr 1
      simp only [M, Sum.elim_inr, h_step_26650, mul_one]
      field_simp [aux_sym_5293 (some j)]
    simp only [h1, h2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  refine aux_eq_lem_7168 hR hMp (E := E ^ (∑ i, aux_sym_8248 p I i)) ?_ (n1 := π₀ none ^ (θ * p ^ m -
    ∑ a, aux_sym_8248 p I (.inl a))) (h12 := by rw [← pow_add, Nat.sub_add_cancel h_step_6090]) ?_ h_step_45916 ?_
  · rw [map_pow, map_inv₀, map_intCast, ← mul_pow, mul_inv_cancel₀ hE, one_pow]
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (π (some j)).coeff 0 ^ (aux_sym_8248 p I (.inr j) - l' * p ^ m) *
      (π (some j)).coeff 0 ^ (l' * p ^ m) =
      (π (some j)).coeff 0 ^ aux_sym_8248 p I (.inr j)
    rw [← pow_add, Nat.sub_add_cancel (aux_sym_8976 j)]
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hE))
      (pow_ne_zero _ (aux_sym_5293 none))) (pow_ne_zero _ ?_)
    exact Finset.prod_ne_zero_iff.2 fun j _ => aux_sym_5293 (some j)


end aux_sym_5167.V.AuxNs391
