module
public import Proofs.WittVector.WittMvpolyRingHomEq12

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391.AuxNs4217
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs27 aux_sym_5167.aux_sym_10678.AuxNs5246 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.aux_sym_10678.Core (AuxNs4661)
open Fintype (card)

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def wittCoeffDef_5 {σ S : Type} [DecidableEq σ] [CommRing S] {r' r : ℕ}
    (x : aux_sym_3628 p (σ ⊕ Fin r) S) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p S) :
    σ ⊕ Fin r → Fin r' ⊕ Fin r → S :=
  fun l => Sum.elim (fun a => (x l).coeff 0 * (ν (l, a)).coeff 0)
    fun k => if l = .inr k then (x (.inr k)).coeff 0 else 0

def auxDef_11781 (K σ : Type) [Field K] (r' r : ℕ) :
    aux_sym_3628 p (σ ⊕ Fin r) (AuxStruct4 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun l => aux_sym_3790 p _ K (.inl l)

def auxDef_6763 (K σ : Type) [Field K] (r' r : ℕ) :
    (σ ⊕ Fin r) × Fin r' → WittVector p (AuxStruct4 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun la => aux_sym_3790 p _ K (.inr la)

def coeffDef_46 (K σ : Type) [Field K] [DecidableEq σ] (r' r w : ℕ) (Q : AuxNs536 K (m + 1) (σ ⊕ Fin r))
    (I : aux_sym_87 fun _ : Fin r' ⊕ Fin r => m + 1) :
    AuxStruct4 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
  (aux_sym_378 p m (wittCoeffDef_5 (auxDef_11781 (p := p) (m := m) K σ r' r) (auxDef_6763 K σ r' r))
    (aux_decl_365 p m w (shift p m (auxDef_11781 K σ r' r) Q))).coeff I

lemma coeff_of_witt_lem_13 {K Ω σ : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq σ]
    {r' r : ℕ} (w : ℕ) (Q : AuxNs536 K (m + 1) (σ ⊕ Fin r)) (I : aux_sym_87 fun _ : Fin r' ⊕ Fin r => m + 1)
    (x : aux_sym_3628 p (σ ⊕ Fin r) Ω) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) :
    ev K _ (Sum.elim x ν) (coeffDef_46 (p := p) (m := m) K σ r' r w Q I) =
      (aux_sym_378 p m (wittCoeffDef_5 x ν) (aux_decl_365 p m w (shift p m x Q))).coeff I := by
  classical
  set φ := ev K (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) (Sum.elim x ν) with hφ
  have hu : ∀ (v : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r') (j : ℕ), j < m + 1 →
      φ ((aux_sym_3790 p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j) =
        (Sum.elim x ν v).coeff j := by
    intro v j hj
    have hX : (aux_sym_3790 p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j =
        X (⟨(v, j), hj⟩ : aux_sym_384 fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) := by
      simp only [aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte]
      rfl
    rw [hX, hφ]
    exact aux_sym_4249.AuxNs4096.aux_sym_9450.aux_lem_23598 (p := p) (K := K) (Sum.elim x ν) _
  have hcols : (fun l k => (φ : _ →+* Ω)
      (wittCoeffDef_5 (auxDef_11781 (p := p) (m := m) K σ r' r) (auxDef_6763 K σ r' r) l k)) =
      wittCoeffDef_5 x ν := by
    funext l k
    rcases k with a | k
    · simp only [wittCoeffDef_5, Sum.elim_inl, auxDef_11781, auxDef_6763, RingHom.coe_coe, map_mul]
      rw [hu _ 0 (Nat.succ_pos m), hu _ 0 (Nat.succ_pos m)]
      rfl
    · simp only [wittCoeffDef_5, Sum.elim_inr, auxDef_11781, RingHom.coe_coe]
      split_ifs
      · rw [hu _ 0 (Nat.succ_pos m)]
        rfl
      · exact map_zero _
  have hshift : shift p m (aux_sym_3628.map (φ : _ →+* Ω) (auxDef_11781 (p := p) (m := m) K σ r' r)) Q =
      shift p m x Q := by
    refine aux_eq_lem_11403 (fun l j hj => ?_) Q
    simp only [aux_sym_3628.map, auxDef_11781, WittVector.map_coeff, RingHom.coe_coe]
    rw [hu _ j hj]
    rfl
  have h1 : φ (coeffDef_46 (p := p) (m := m) K σ r' r w Q I) =
      ((aux_sym_378 p m (wittCoeffDef_5 (auxDef_11781 (p := p) (m := m) K σ r' r) (auxDef_6763 K σ r' r))
        (aux_decl_365 p m w (shift p m (auxDef_11781 K σ r' r) Q))).map (φ : _ →+* Ω)).coeff I :=
    (coeff_map _ _ _).symm
  rw [h1, aux_eq_lem_1133, eq_of_ring_hom_lem_446, aux_lem_12284 φ, hshift, hcols]

lemma aux_mem_lem_486 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ')
    {f : AuxStruct4 K dep} (hf : f ∈ submoduleDef_45 p dep K 1 γ) : f ∈ submoduleDef_45 p dep K 1 γ' := by
  rw [aux_sym_6919] at hf ⊢
  exact fun a ha => (hf a ha).trans h

omit [Fact p.Prime] in
lemma aux_le_lem_1892 {ι : Type} {dep : ι → ℕ} (a : aux_sym_87 dep) :
    0 ≤ aux_sym_377 p (1 : ι → ℝ) a := by
  rw [aux_sym_377, Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ => by
    simp only [Pi.one_apply, one_mul, aux_sym_3308, nsmul_eq_mul]
    positivity

lemma aux_mem_lem_2416 {ι K : Type} [CommRing K] {dep : ι → ℕ} :
    (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 0 := by
  rw [aux_sym_6919]
  intro a ha
  have : a = 0 := by
    have h1 : (1 : AuxStruct4 K dep) = monomial 0 1 := rfl
    rw [h1] at ha
    simpa using support_monomial_subset ha
  subst this
  simp [aux_sym_377]

lemma aux_mem_lem_748 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {f : AuxStruct4 K dep}
    (hf : f ∈ submoduleDef_45 p dep K 1 γ) (n : ℕ) : f ^ n ∈ submoduleDef_45 p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using aux_mem_lem_2416
  | succ n ih =>
    rw [pow_succ]
    have := aux_sym_3570 ih hf
    convert this using 2
    push_cast
    ring

lemma aux_mem_lem_780 {ι K : Type} [CommRing K] (v : aux_sym_384 fun _ : ι => m + 1)
    (aux_sym_6589 : v.1.2 = 0) : (X v : AuxStruct4 K fun _ : ι => m + 1) ∈ submoduleDef_45 p _ K 1 (1 / (p : ℝ) ^ m) := by
  rw [aux_sym_6919]
  intro a ha
  have : a = Finsupp.single v 1 := by simpa using support_monomial_subset ha
  subst this
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, one_mul, aux_sym_3308, aux_sym_6589,
    one_smul, zero_add, pow_one, zero_smul]
  rw [pow_succ]
  field_simp
  rfl

lemma coeff_mem_lem_28 {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F G : AuxStruct4 (AuxStruct4 K dep) fun _ : κ => m + 1} {γ γ' : ℝ} (hF : ∀ b, F.coeff b ∈ submoduleDef_45 p dep K 1 γ)
    (hG : ∀ b, G.coeff b ∈ submoduleDef_45 p dep K 1 γ') : ∀ b, (F * G).coeff b ∈ submoduleDef_45 p dep K 1 (γ + γ') := by
  classical
  intro b
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => aux_sym_3570 (hF _) (hG _)

lemma coeff_mem_lem_52 {ι κ K : Type} [CommRing K] {dep : ι → ℕ} :
    ∀ b, (1 : AuxStruct4 (AuxStruct4 K dep) fun _ : κ => m + 1).coeff b ∈ submoduleDef_45 p dep K 1 0 := by
  classical
  intro b
  rw [coeff_one]
  split_ifs
  · exact aux_mem_lem_2416
  · exact Submodule.zero_mem _

lemma coeff_lem_87 {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F : AuxStruct4 (AuxStruct4 K dep) fun _ : κ => m + 1} {γ : ℝ} (hF : ∀ b, F.coeff b ∈ submoduleDef_45 p dep K 1 γ) (n : ℕ) :
    ∀ b, (F ^ n).coeff b ∈ submoduleDef_45 p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using coeff_mem_lem_52 (p := p) (m := m)
  | succ n ih =>
    rw [pow_succ]
    intro b
    have := coeff_mem_lem_28 ih hF b
    convert this using 2
    push_cast
    ring

lemma coeff_prod_mem_of_finset_lem {ι κ K α : Type} [CommRing K] {dep : ι → ℕ}
    (s : Finset α) (F : α → AuxStruct4 (AuxStruct4 K dep) fun _ : κ => m + 1) (γ : α → ℝ)
    (hF : ∀ i ∈ s, ∀ b, (F i).coeff b ∈ submoduleDef_45 p dep K 1 (γ i)) :
    ∀ b, (∏ i ∈ s, F i).coeff b ∈ submoduleDef_45 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_mem_lem_52 (p := p) (m := m)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeff_mem_lem_28 (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

lemma aux_mem_lem_976 {K σ : Type} [Field K] {r' r : ℕ} {γ : ℝ}
    {f : AuxStruct4 K fun _ : σ ⊕ Fin r => m + 1} (hf : f ∈ submoduleDef_45 p _ K 1 γ) :
    ev K _ (auxDef_11781 (p := p) (m := m) K σ r' r) f ∈ submoduleDef_45 p _ K 1 γ := by
  let φ : (aux_sym_384 fun _ : σ ⊕ Fin r => m + 1) →
      aux_sym_384 fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
    fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩
  have hφ : Function.Injective φ := by
    intro v w h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h'
    exact Prod.ext h'.1 h'.2
  have he : ev K _ (auxDef_11781 (p := p) (m := m) K σ r' r) f = rename φ f := by
    have : ev K _ (auxDef_11781 (p := p) (m := m) K σ r' r) = rename φ := by
      apply MvPolynomial.algHom_ext
      intro v
      rw [aux_sym_4249.AuxNs4096.aux_sym_9450.aux_lem_23598, rename_X]
      simp only [auxDef_11781, aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790, WittVector.coeff_mk]
      split_ifs with h
      · rfl
      · exact absurd v.2 h
    rw [this]
  classical
  rw [he, aux_sym_6919]
  rw [aux_sym_6919] at hf
  intro a ha
  rw [support_rename_of_injective hφ, Finset.mem_image] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  refine le_trans (le_of_eq ?_) (hf c hc)
  simp only [aux_sym_377, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

lemma aux_mem_lem_144 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (d : ℕ)
    (Q : AuxStruct4 K fun _ : ι => m + 1) (hQ : ∀ b ∈ Q.support, ∀ l, aux_sym_8248 p b l ≤ (d + 1) * p ^ m)
    (a : aux_sym_87 fun _ : ι => m + 1) :
    aux_sym_4249.AuxNs4096.aux_sym_9450.D p K a Q ∈
      submoduleDef_45 p _ K 1 (((card ι * (d + 1) : ℕ) : ℝ) - aux_sym_377 p 1 a) := by
  rw [aux_sym_6919]
  intro c hc
  obtain ⟨b, hb, h_step_50472⟩ := aux_eq_lem_3130 hc
  rw [sum_eq_lem_677, sum_eq_lem_677]
  have hsum : ∑ i, aux_sym_8248 p b i = ∑ i, aux_sym_8248 p c i + ∑ i, aux_sym_8248 p a i := by
    rw [h_step_50472]; simp [Finset.sum_add_distrib]
  have hb' : ∑ i, aux_sym_8248 p b i ≤ card ι * ((d + 1) * p ^ m) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (aux_sym_8248 p b) ((d + 1) * p ^ m)
      (fun i _ => hQ b hb i)
    simpa using this
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  have h1 : ((∑ i, aux_sym_8248 p c i : ℕ) : ℝ) + ((∑ i, aux_sym_8248 p a i : ℕ) : ℝ) ≤
      ((card ι * ((d + 1) * p ^ m) : ℕ) : ℝ) := by
    exact_mod_cast hsum ▸ hb'
  push_cast at h1 ⊢
  nlinarith

lemma coeff_mem_lem_56 {ι K : Type} [Field K] (i : ι) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K i).coeff 0 ∈ submoduleDef_45 p _ K 1 (1 / (p : ℝ) ^ m) := by
  have : (aux_sym_3790 p (fun _ : ι => m + 1) K i).coeff 0 = X ⟨(i, 0), Nat.succ_pos m⟩ := by
    simp [aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790, WittVector.coeff_mk]
  rw [this]
  exact aux_mem_lem_780 _ rfl

lemma aux_mem_lem_2356 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (l : σ ⊕ Fin r) (k : Fin r' ⊕ Fin r) :
    wittCoeffDef_5 (auxDef_11781 (p := p) (m := m) K σ r' r) (auxDef_6763 K σ r' r) l k ∈
      submoduleDef_45 p _ K 1 (2 / (p : ℝ) ^ m) := by
  rcases k with a | k
  · have := aux_sym_3570 (coeff_mem_lem_56 (p := p) (m := m) (K := K) (Sum.inl l))
      (coeff_mem_lem_56 (p := p) (m := m) (K := K) (Sum.inr (l, a)))
    refine aux_mem_lem_486 (le_of_eq ?_) this
    ring
  · simp only [wittCoeffDef_5, Sum.elim_inr]
    split_ifs
    · refine aux_mem_lem_486 ?_ (coeff_mem_lem_56 (p := p) (m := m) (K := K) _)
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ m := by positivity
      have h2 : 2 / (p : ℝ) ^ m = 2 * (1 / (p : ℝ) ^ m) := by ring
      linarith
    · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma coeff_mem_lem_42 {ι κ K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {c : AuxStruct4 K dep}
    (hc : c ∈ submoduleDef_45 p dep K 1 γ) (w : aux_sym_384 fun _ : κ => m + 1) (b : aux_sym_87 fun _ : κ => m + 1) :
    (C c * X w : AuxStruct4 (AuxStruct4 K dep) fun _ : κ => m + 1).coeff b ∈ submoduleDef_45 p dep K 1 γ := by
  classical
  rw [coeff_C_mul, coeff_X]
  split_ifs
  · rw [mul_one]; exact hc
  · rw [mul_zero]; exact Submodule.zero_mem _

lemma coeff_sum_mem_lem_4 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (v : aux_sym_384 fun _ : σ ⊕ Fin r => m + 1) (b : aux_sym_87 fun _ : Fin r' ⊕ Fin r => m + 1) :
    (∑ k, C (wittCoeffDef_5 (auxDef_11781 (p := p) (m := m) K σ r' r) (auxDef_6763 K σ r' r) v.1.1 k ^
        p ^ v.1.2) * (X ⟨(k, v.1.2), v.2⟩ : AuxStruct4 _ fun _ : Fin r' ⊕ Fin r => m + 1)).coeff b ∈
      submoduleDef_45 p _ K 1 (2 * aux_sym_3308 p v) := by
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun k _ => coeff_mem_lem_42 ?_ _ _
  refine aux_mem_lem_486 (le_of_eq ?_) (aux_mem_lem_748 (aux_mem_lem_2356 v.1.1 k) _)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308]
  push_cast
  rw [pow_succ, pow_succ]
  field_simp

lemma coeff_mem_lem_43 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ} {θ : ℝ}
    (F : AuxStruct4 (AuxStruct4 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) fun _ : σ ⊕ Fin r => m + 1)
    (hF : ∀ a, F.coeff a ∈ submoduleDef_45 p _ K 1 (θ - aux_sym_377 p 1 a)) (aux_sym_8921 : ∀ a ∈ F.support, aux_sym_377 p 1 a ≤ θ)
    (I : aux_sym_87 fun _ : Fin r' ⊕ Fin r => m + 1) :
    (aux_sym_378 p m (wittCoeffDef_5 (auxDef_11781 (p := p) (m := m) K σ r' r) (auxDef_6763 K σ r' r))
      F).coeff I ∈
      submoduleDef_45 p _ K 1 (2 * θ) := by
  classical
  rw [F.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aux_sym_378, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have aux_sym_8200 := coeff_prod_mem_of_finset_lem (p := p) (m := m) (K := K) a.support _ (fun v => a v * (2 * aux_sym_3308 p v))
    (fun v _ => coeff_lem_87 (coeff_sum_mem_lem_4 (K := K) (σ := σ) (r' := r') (r := r) v) (a v))
  have hC : ∀ b, (C (F.coeff a) : AuxStruct4 _ fun _ : Fin r' ⊕ Fin r => m + 1).coeff b ∈
      submoduleDef_45 p _ K 1 (θ - aux_sym_377 p 1 a) := by
    intro b
    rw [coeff_C]
    split_ifs
    · exact hF a
    · exact Submodule.zero_mem _
  have := coeff_mem_lem_28 hC aux_sym_8200 I
  refine aux_mem_lem_486 ?_ this
  have hsum : ∑ v ∈ a.support, (a v : ℝ) * (2 * aux_sym_3308 p v) = 2 * aux_sym_377 p 1 a := by
    simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  have := aux_sym_8921 a ha
  linarith

lemma card_mem_lem_2 {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] {r' r : ℕ}
    (D w : ℕ) (Q : AuxNs536 K (m + 1) (σ ⊕ Fin r))
    (hQ : ∀ a ∈ Q.support, ∀ l, aux_sym_8248 p a l ≤ (D + 1) * p ^ m)
    (I : aux_sym_87 fun _ : Fin r' ⊕ Fin r => m + 1) :
    coeffDef_46 (p := p) (m := m) K σ r' r w Q I ∈
      submoduleDef_45 p _ K 1 (3 * (card (σ ⊕ Fin r) * (D + 1)) : ℕ) := by
  classical
  have h_step_54337 : (0 : ℝ) ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by positivity
  have hF : ∀ a, (aux_decl_365 p m w (shift p m (auxDef_11781 (p := p) (m := m) K σ r' r) Q)).coeff a ∈
      submoduleDef_45 p _ K 1 (((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) - aux_sym_377 p 1 a) := by
    intro a
    rw [aux_decl_365, coeff_weightedHomogeneousComponent]
    split_ifs
    · rw [aux_lem_10760]
      exact aux_mem_lem_976 (aux_mem_lem_144 D Q hQ a)
    · exact Submodule.zero_mem _
  have aux_sym_8921 : ∀ a ∈ (aux_decl_365 p m w (shift p m (auxDef_11781 (p := p) (m := m) K σ r' r) Q)).support,
      aux_sym_377 p 1 a ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by
    intro a ha
    have aux_sym_8036 := mem_support_iff.mp ha
    have h := hF a
    rw [aux_sym_6919] at h
    obtain ⟨c, hc⟩ : ((aux_decl_365 p m w (shift p m (auxDef_11781 (p := p) (m := m) K σ r' r) Q)).coeff
        a).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => aux_sym_8036 (support_eq_empty.mp h)
    have := h c hc
    have := aux_le_lem_1892 (p := p) c
    linarith
  refine aux_mem_lem_486 ?_ (coeff_mem_lem_43 _ hF aux_sym_8921 I)
  push_cast
  push_cast at h_step_54337
  linarith

lemma aux_lem_13960 {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (P : AuxStruct4 S fun _ : ι => m + 1) :
    aux_sym_378 p m (fun l k : ι => if l = k then (1 : S) else 0) P = P := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : aux_sym_378 p m (fun l k : ι => if l = k then (1 : S) else 0) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [aux_sym_378, aeval_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single v.1.1]
    · simp
      rfl
    · intro k _ hk
      simp [Ne.symm hk, hp]
    · simp
  rw [h]
  rfl

lemma ne_zero_of_witt_coeff_lem (hInv : AuxNs440) {K Ω σ κ : Type} [Field K] [CharP K p] [Field Ω]
    [Algebra K Ω] [Finite σ] [DecidableEq σ] [Fintype κ] {r' r : ℕ}
    (Q : AuxNs536 K (m + 1) (σ ⊕ Fin r)) (x : aux_sym_3628 p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
    (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) (w : ℕ) (hx : ∀ l, (x l).coeff 0 ≠ 0)
    (hw : AuxNs4698 p m w (shift p m x Q)) (aux_sym_8119 : auxDef_8789 p m K x fun l k => (x l).coeff 0 * A l k)
    (h_step_26873 : ∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω),
      ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a)
    (hP : aux_decl_365 p m w (shift p m x Q) ≠ 0) :
    aux_sym_378 p m (wittCoeffDef_5 x ν) (aux_decl_365 p m w (shift p m x Q)) ≠ 0 := by
  have := Fintype.ofFinite σ
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  intro hT
  apply hP
  choose aux_sym_1749 aux_sym_6002 h_step_51704 using fun l' : σ ⊕ Fin r => h_step_26873 fun s =>
    (if (Sum.inl s : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inl s)).coeff 0
  let aux_sym_1951 : Fin r' ⊕ Fin r → σ ⊕ Fin r → Ω := fun a l' => Sum.elim (fun a => aux_sym_6002 l' a)
    (fun k => (if (Sum.inr k : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inr k)).coeff 0 -
      ∑ a, (ν (.inr k, a)).coeff 0 * aux_sym_6002 l' a - ∑ k', A (.inr k) k' * aux_sym_1749 l' k') a
  let b : κ → σ ⊕ Fin r → Ω := fun k l' => aux_sym_1749 l' k
  have aux_sym_10209 : ∀ l l', (if l = l' then (1 : Ω) else 0) = ∑ a, wittCoeffDef_5 x ν l a * aux_sym_1951 a l' +
      ∑ k, algebraMap Ω Ω ((x l).coeff 0 * A l k) * b k l' := by
    intro l l'
    rcases l with s | k
    · have h := h_step_51704 l' s
      have hx0 := hx (.inl s)
      simp only [wittCoeffDef_5, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, aux_sym_1951, b,
        reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero, add_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
      have e1 : ∑ a, (x (.inl s)).coeff 0 * (ν (.inl s, a)).coeff 0 * aux_sym_6002 l' a +
          ∑ k, (x (.inl s)).coeff 0 * A (.inl s) k * aux_sym_1749 l' k = (x (.inl s)).coeff 0 *
          (∑ k, A (.inl s) k * aux_sym_1749 l' k + ∑ a, (ν (.inl s, a)).coeff 0 * aux_sym_6002 l' a) := by
        simp only [mul_add, Finset.mul_sum, mul_assoc]
        ring
      rw [e1, ← h]
      field_simp
    · have hx0 := hx (.inr k)
      simp only [wittCoeffDef_5, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, aux_sym_1951, b,
        Algebra.algebraMap_self, RingHom.id_apply, Sum.inr.injEq, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp
      simp only [Finset.mul_sum, mul_assoc]
      ring
  have key := hInv p m K Ω (σ ⊕ Fin r) κ (σ ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw
    aux_sym_8119 Ω (fun l l' => ∑ a, wittCoeffDef_5 x ν l a * aux_sym_1951 a l') b
  have h_step_55675 : (fun l a => ∑ a', wittCoeffDef_5 x ν l a' * aux_sym_1951 a' a +
      ∑ k, algebraMap Ω Ω ((fun l k => (x l).coeff 0 * A l k) l k) * b k a) =
      fun l k => if l = k then (1 : Ω) else 0 := by
    funext l a
    exact (aux_sym_10209 l a).symm
  rw [h_step_55675, Algebra.algebraMap_self, MvPolynomial.map_id, aux_lem_13960, ← sum_eq_lem_156, hT, map_zero] at key
  exact key
end Section

end aux_sym_5167.V.AuxNs391.AuxNs4217
