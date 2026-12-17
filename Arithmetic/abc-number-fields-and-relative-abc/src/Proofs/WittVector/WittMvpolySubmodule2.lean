module
public import Proofs.WittVector.WittMvpolyFinrankLt
public import Proofs.Topology.ZmodPrimeTendsto2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

abbrev auxDef_2553 (d n : ℕ) : Fin d → ℕ := fun _ => n

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def aux_sym_3591 (v : Fin 3) (e : ℕ) : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_2553 3 (m + 1))) :=
  ![sig v e (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K) 0, sig v e (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K) 1]

def aux_decl_227 : aux_sym_384 (auxDef_2553 3 (m + 1)) := ⟨(1, 0), Nat.succ_pos m⟩

def submoduleDef_121 (s : ℝ) : Submodule K (AuxStruct4 K (auxDef_2553 3 (m + 1))) := restrictSupport K {a | s ≤ (a (aux_decl_227 m) : ℝ) / (p : ℝ) ^ m}

def submoduleComapIInfDef_2 (v : Fin 3) (e : ℕ) (g : ℝ) : Submodule K (AuxStruct4 K (auxDef_2553 2 (m + 1))) :=
  ⨅ I : aux_sym_87 (auxDef_2553 2 (m + 1)), (submoduleDef_121 p K m (g - (e + m + 1) * aux_sym_377 p 1 I)).comap
    ((ev K _ (aux_sym_3591 p K m v e)).toLinearMap ∘ₗ D p K I)

def aux_sym_5976 (r : ℕ) (l T s : ℝ) : Submodule K (AuxStruct4 K (auxDef_2553 2 (m + 1))) :=
  (⨅ i : Fin 2, submoduleDef_45 p _ K (aux_sym_5845 {i}) (T * (l + s))) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), submoduleComapIInfDef_2 p K m v e (T * ((e - 1) * l - s * e))

def submoduleDef_110 (r : ℕ) (l T s δ : ℝ) : Submodule K (AuxStruct4 K (auxDef_2553 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ aux_sym_5976 p K m r l T s, ∃ A ∈ submoduleDef_45 p _ K 1 δ, x = P * A}

variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : AuxStruct4 K (auxDef_2553 2 (m + 1))}

theorem aux_iff_lem_488 {v : Fin 3} {e : ℕ} {g : ℝ} : P ∈ submoduleComapIInfDef_2 p K m v e g ↔
    ∀ I, ev K _ (aux_sym_3591 p K m v e) (D p K I P) ∈ submoduleDef_121 p K m (g - (e + m + 1) * aux_sym_377 p 1 I) := by
  simp [submoduleComapIInfDef_2, Submodule.mem_iInf]

theorem aux_iff_lem_707 : P ∈ aux_sym_5976 p K m r l T s ↔ (∀ i : Fin 2, P ∈ submoduleDef_45 p _ K (aux_sym_5845 {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ submoduleComapIInfDef_2 p K m v e (T * ((e - 1) * l - s * e)) := by
  simp [aux_sym_5976, Submodule.mem_iInf]

omit [Fact p.Prime] in
private theorem aux_iff_lem_150 {Q : AuxStruct4 K (auxDef_2553 3 (m + 1))} :
    Q ∈ submoduleDef_121 p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (aux_decl_227 m) : ℝ) / (p : ℝ) ^ m := Iff.rfl

omit [Fact p.Prime] in
private theorem aux_mem_lem_386 {Q : AuxStruct4 K (auxDef_2553 3 (m + 1))} (h : Q ∈ submoduleDef_121 p K m s) (hs : s' ≤ s) :
    Q ∈ submoduleDef_121 p K m s' :=
  aux_iff_lem_150.2 fun a ha => hs.trans (aux_iff_lem_150.1 h a ha)

omit [Fact p.Prime] in
private theorem aux_mem_lem_1107 (Q : AuxStruct4 K (auxDef_2553 3 (m + 1))) (hs : s ≤ 0) : Q ∈ submoduleDef_121 p K m s :=
  aux_iff_lem_150.2 fun _ _ => hs.trans (by positivity)

omit [Fact p.Prime] in
private theorem aux_mem_lem_82 {Q R : AuxStruct4 K (auxDef_2553 3 (m + 1))} (h : Q ∈ submoduleDef_121 p K m s) (h' : R ∈ submoduleDef_121 p K m s') :
    Q * R ∈ submoduleDef_121 p K m (s + s') := by
  refine aux_iff_lem_150.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := aux_eq_lem_6317 ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (aux_iff_lem_150.1 h b hb) (aux_iff_lem_150.1 h' c hc)

private theorem aux_sym_6652 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : AuxStruct4 K dep}
    (h : Q ∈ submoduleDef_45 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hγ

private theorem aux_mem_lem_2416 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  simpa using aux_mem_lem_1507 (p := p) (ω := ω) (γ := 0) (Q := (0 : AuxStruct4 K dep)) (zero_mem _) 0

private theorem aux_le_lem_1892 {ι : Type} {dep : ι → ℕ} (a : aux_sym_87 dep) : 0 ≤ aux_sym_377 p 1 a :=
  aux_le_lem_931 (fun _ => zero_le_one) a

private theorem aux_mem_lem_2050 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ submoduleComapIInfDef_2 p K m v e g) (hg : g' ≤ g) :
    P ∈ submoduleComapIInfDef_2 p K m v e g' :=
  aux_iff_lem_488.2 fun I => aux_mem_lem_386 (aux_iff_lem_488.1 h I) (by linarith)

private theorem aux_mem_lem_1352 (v : Fin 3) (e : ℕ) (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) : P ∈ submoduleComapIInfDef_2 p K m v e 0 := by
  refine aux_iff_lem_488.2 fun I => aux_mem_lem_1107 _ ?_
  have : 0 ≤ ((e : ℝ) + m + 1) * aux_sym_377 p 1 I := mul_nonneg (by positivity) (aux_le_lem_1892 I)
  linarith

theorem aux_mem_lem_945 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ submoduleComapIInfDef_2 p K m v e g) (h' : P' ∈ submoduleComapIInfDef_2 p K m v e g') :
    P * P' ∈ submoduleComapIInfDef_2 p K m v e (g + g') := by
  refine aux_iff_lem_488.2 fun I => ?_
  rw [aux_lem_3213, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hI : aux_sym_377 p 1 I = aux_sym_377 p 1 q.1 + aux_sym_377 p 1 q.2 := by
    rw [← aux_lem_25787, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  rw [map_mul]
  refine aux_mem_lem_386 (aux_mem_lem_82 (aux_iff_lem_488.1 h q.1) (aux_iff_lem_488.1 h' q.2)) (le_of_eq ?_)
  rw [hI]; ring

theorem aux_mem_lem_1656 {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ submoduleComapIInfDef_2 p K m v e g) (I : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    D p K I P ∈ submoduleComapIInfDef_2 p K m v e (g - (e + m + 1) * aux_sym_377 p 1 I) := by
  refine aux_iff_lem_488.2 fun J => ?_
  rw [← Module.End.mul_apply, coeff_sum_mem_lem_7, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (aux_mem_lem_386 (aux_iff_lem_488.1 h L) (le_of_eq ?_))
  have h_step_50472 : aux_sym_8248 p L = aux_sym_8248 p J + aux_sym_8248 p I := by simpa using hL
  have aux_sym_8921 : aux_sym_377 p 1 L = aux_sym_377 p 1 J + aux_sym_377 p 1 I := by
    simp only [sum_eq_lem_677, h_step_50472, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [aux_sym_8921]; ring

theorem aux_mem_lem_1179 : (1 : AuxStruct4 K (auxDef_2553 2 (m + 1))) ∈ aux_sym_5976 p K m r l 0 s := by
  refine aux_iff_lem_707.2 ⟨fun i => ?_, fun v e _ _ => ?_⟩
  · rw [zero_mul]; exact aux_mem_lem_2416
  · rw [zero_mul]; exact aux_mem_lem_1352 v e 1

theorem aux_mem_lem_2032 (h : P ∈ aux_sym_5976 p K m r l T s) (h' : P' ∈ aux_sym_5976 p K m r l T' s) : P * P' ∈ aux_sym_5976 p K m r l (T + T') s := by
  obtain ⟨hd, aux_sym_6589⟩ := aux_iff_lem_707.1 h
  obtain ⟨hd', hv'⟩ := aux_iff_lem_707.1 h'
  refine aux_iff_lem_707.2 ⟨fun i => ?_, fun v e he aux_sym_3326 => ?_⟩
  · rw [add_mul]; exact aux_sym_3570 (hd i) (hd' i)
  · rw [add_mul]; exact aux_mem_lem_945 (aux_sym_6589 v e he aux_sym_3326) (hv' v e he aux_sym_3326)

theorem aux_mem_lem_893 (h : P ∈ aux_sym_5976 p K m r l T s) {I : aux_sym_87 (auxDef_2553 2 (m + 1))} (hI : 2 * (m + 1) * aux_sym_377 p 1 I ≤ T) :
    D p K I P ∈ aux_sym_5976 p K m r l T (s + 1) := by
  obtain ⟨hd, aux_sym_6589⟩ := aux_iff_lem_707.1 h
  have hI0 : 0 ≤ aux_sym_377 p 1 I := aux_le_lem_1892 I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  refine aux_iff_lem_707.2 ⟨fun i => aux_sym_6652 (aux_mem_lem_2196 I (hd i)) ?_, fun v e he aux_sym_3326 => aux_mem_lem_2050 (aux_mem_lem_1656 (aux_sym_6589 v e he aux_sym_3326) I) ?_⟩
  · have : 0 ≤ aux_sym_377 p (aux_sym_5845 {i}) I := aux_le_lem_931 (fun l => by unfold aux_sym_5845; split_ifs <;> norm_num) I
    linarith
  · have aux_sym_7719 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2     * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) *     aux_sym_377 p 1 I ≤ 2 * (m + 1) * e * aux_sym_377 p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * aux_sym_377 p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    linarith

theorem aux_le_lem_1114 (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    aux_sym_5976 p K m r l T' s ≤ aux_sym_5976 p K m r l T (s + 1) := by
  intro P h
  obtain ⟨aux_sym_8921, aux_sym_6589⟩ := aux_iff_lem_707.1 h
  refine aux_iff_lem_707.2 ⟨fun i => aux_sym_6652 (aux_sym_8921 i) ?_, fun v e he aux_sym_3326 => aux_mem_lem_2050 (aux_sym_6589 v e he aux_sym_3326) ?_⟩
  · have : T' * (l + s) ≤ T * (l + s) := mul_le_mul_of_nonneg_right hT (by linarith)
    linarith
  · have aux_sym_7719 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h1 : (T - T') * l * (e -     1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right hd (by linarith)
    have h2 : 0 ≤ (T - T') * s * e    := mul_nonneg (mul_nonneg (by linarith) hs) (by linarith)
    linarith

theorem aux_le_lem_4791 : aux_sym_5976 p K m r l T s ≤ submoduleDef_45 p _ K 1 (2 * (T * (l + s))) := by
  intro P h
  obtain ⟨hd, -⟩ := aux_iff_lem_707.1 h
  refine aux_sym_6919.2 fun a ha => ?_
  have hsum : aux_sym_377 p 1 a = aux_sym_377 p (aux_sym_5845 {0}) a + aux_sym_377 p (aux_sym_5845 {1}) a := by
    simp [sum_eq_lem_677, aux_sym_5845, Fin.sum_univ_two]
  have h0 := aux_sym_6919.1 (hd 0) a ha
  have h1 := aux_sym_6919.1 (hd 1) a ha
  linarith

variable (p m) in
private def auxDef_6818 (v : aux_sym_384 (auxDef_2553 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem aux_lem_25494 (σ : ℤ) (t : Fin 3) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) (if t = 1 then 0 else σ) m (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < auxDef_2553 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : aux_sym_384 (auxDef_2553 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K t).coeff j = X w := by
    rw [aux_sym_3790, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * auxDef_6818 p m w := by
    by_cases ht : t = 1 <;> simp [auxDef_6818, w, ht]
  rw [hc, hw]
  exact aux_sym_6310.aux_mem_lem_2527 (R := K) (fun v => σ * auxDef_6818 p m v) w

private theorem aux_lem_10563 (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) σ m (aux_sym_3591 p K m v e i) := by
  have h0 := aux_lem_25494 (p := p) (K := K) (m := m) σ 0
  have h1 := aux_lem_25494 (p := p) (K := K) (m := m) σ 1
  have h2 := aux_lem_25494 (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hl := ((h1.pow e).mul h2).aux_lem_439 (δ := σ) (by ring)
  have hsub := hl.add h0.aux_sym_191
  rw [← sub_eq_add_neg] at hsub
  fin_cases v <;> fin_cases i
  exacts [hl, h0, h0, hl, hsub, h0]

private theorem finsupp_sum_eq_lem_7 {v : Fin 3} {e : ℕ} {a : aux_sym_87 (auxDef_2553 2 (m + 1))} {c : K}
    {b : aux_sym_87 (auxDef_2553 3 (m + 1))} (hb : b ∈ (ev K _ (aux_sym_3591 p K m v e) (monomial a c)).support) :
    Finsupp.weight (auxDef_6818 p m) b = ∑ i, (aux_sym_8248 p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (auxDef_6818 p m) b ≤ σ * ∑ i, (aux_sym_8248 p a i : ℤ) := by
    intro σ
    have aux_sym_398 : ev K _ (aux_sym_3591 p K m v e) (monomial a c) ∈
        (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v).F (σ * ∑ i, (aux_sym_8248 p a i : ℤ)) := by
      refine mem_of_alg_hom_coeff_lem_2 (K := K) (dep := auxDef_2553 2 (m + 1)) (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) (aux_sym_6310.aux_mono_lem_153 _)
        (fun c => ?_) (z := aux_sym_3591 p K m v e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact aux_sym_6310.aux_mem_lem_2219 _ c
      · exact aux_lem_10563 σ v e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 aux_sym_398 b hb
    have hσ : Finsupp.weight (fun v => σ * auxDef_6818 p m v) b = σ * Finsupp.weight (auxDef_6818 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem finsupp_lem_2 {v : Fin 3} {e : ℕ} {I : aux_sym_87 (auxDef_2553 2 (m + 1))} {b : aux_sym_87 (auxDef_2553 3 (m + 1))}
    (hb : b ∈ (ev K _ (aux_sym_3591 p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, aux_sym_377 p 1 a = (Finsupp.weight (auxDef_6818 p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + aux_sym_377 p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, h_step_50472⟩ := aux_eq_lem_3130 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsupp_sum_eq_lem_7 hb']
  simp only [sum_eq_lem_677, h_step_50472, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem aux_mem_lem_1079 {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ submoduleComapIInfDef_2 p K m v e g)
    (hP : ∀ a ∈ P.support, aux_sym_377 p 1 a = γ) (hP' : ∀ a ∈ P'.support, aux_sym_377 p 1 a ≠ γ) : P ∈ submoduleComapIInfDef_2 p K m v e g := by
  refine aux_iff_lem_488.2 fun I => aux_iff_lem_150.2 fun b hb => aux_iff_lem_150.1 (aux_iff_lem_488.1 h I) b ?_
  have hb' : b ∉ (ev K _ (aux_sym_3591 p K m v e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsupp_lem_2 hb
    obtain ⟨a', ha', hd'⟩ := finsupp_lem_2 hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

theorem aux_ne_zero_lem_226 (h : P ∈ aux_sym_5976 p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ aux_sym_5976 p K m r l T s ∧ P₁ ∈ submoduleDef_85 p _ K 1 γ := by
  classical
  obtain ⟨hd, aux_sym_6589⟩ := aux_iff_lem_707.1 h
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * aux_sym_3308 p v) (aux_sym_377 p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if aux_sym_377 p 1 a = aux_sym_377 p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, aux_sym_377 p 1 a = aux_sym_377 p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have h_step_12352 : ∀ a ∈ (P - P₁).support, aux_sym_377 p 1 a ≠ aux_sym_377 p 1 a₀ := fun a ha aux_sym_8921 => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left aux_sym_8921, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, aux_sym_377 p 1 a₀, fun hz => ?_, aux_iff_lem_707.2 ⟨fun i => ?_, fun v e he aux_sym_3326 => ?_⟩,
    aux_iff_lem_956.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  · exact aux_sym_6919.2 fun a ha => aux_sym_6919.1 (hd i) a (hsupp a ha).2
  · refine aux_mem_lem_1079 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h_step_12352
    rw [add_sub_cancel]
    exact aux_sym_6589 v e he aux_sym_3326

theorem aux_mem_lem_2532 (h : P ∈ submoduleDef_110 p K m r l T s δ) (h' : P' ∈ submoduleDef_110 p K m r l T' s δ') :
    P * P' ∈ submoduleDef_110 p K m r l (T + T') s (δ + δ') := by
  have hmul : submoduleDef_110 p K m r l T s δ * submoduleDef_110 p K m r l T' s δ' ≤ submoduleDef_110 p K m r l (T + T') s (δ + δ') := by
    rw [submoduleDef_110, submoduleDef_110, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨Q, hQ, A, hA, rfl⟩, _, ⟨Q', hQ', A', hA', rfl⟩, rfl⟩
    exact ⟨Q * Q', aux_mem_lem_2032 hQ hQ', A * A', aux_sym_3570 hA hA', by ring⟩
  exact hmul (Submodule.mul_mem_mul h h')

theorem aux_mem_lem_922 (h : P ∈ submoduleDef_110 p K m r l T s δ) (k : ℕ) : P ^ k ∈ submoduleDef_110 p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, aux_mem_lem_1179, 1, aux_mem_lem_2416, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact aux_mem_lem_2532 ih h

theorem aux_le_lem_9429 (h : aux_sym_5976 p K m r l T s ≤ aux_sym_5976 p K m r l T' s') (hδ : δ ≤ δ') :
    submoduleDef_110 p K m r l T s δ ≤ submoduleDef_110 p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, h hQ, A, aux_sym_6652 hA hδ, rfl⟩

end aux_sym_4249.AuxNs4096.aux_sym_9450
