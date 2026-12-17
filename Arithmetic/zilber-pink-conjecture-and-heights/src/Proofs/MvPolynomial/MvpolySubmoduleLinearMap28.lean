module
public import Proofs.WittVector.WittMvpolyFinrankLt2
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

def submoduleDef_121 (s : ℝ) : Submodule K (AuxStruct4 K (auxDef_2553 3 (m + 1))) :=
  restrictSupport K {a | s ≤ (a (aux_decl_227 m) : ℝ) / (p : ℝ) ^ m}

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
  simp only [submoduleComapIInfDef_2, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
    Function.comp_apply, AlgHom.toLinearMap_apply]

theorem aux_iff_lem_707 : P ∈ aux_sym_5976 p K m r l T s ↔ (∀ i : Fin 2, P ∈ submoduleDef_45 p _ K (aux_sym_5845 {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ submoduleComapIInfDef_2 p K m v e (T * ((e - 1) * l - s * e)) := by
  simp only [aux_sym_5976, Submodule.mem_inf, Submodule.mem_iInf]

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
private theorem aux_mem_lem_82 {Q R : AuxStruct4 K (auxDef_2553 3 (m + 1))} (h : Q ∈ submoduleDef_121 p K m s)
    (h' : R ∈ submoduleDef_121 p K m s') : Q * R ∈ submoduleDef_121 p K m (s + s') := by
  refine aux_iff_lem_150.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := aux_eq_lem_6317 ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (aux_iff_lem_150.1 h b hb) (aux_iff_lem_150.1 h' c hc)

private theorem aux_sym_6652 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : AuxStruct4 K dep}
    (h : Q ∈ submoduleDef_45 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hγ

private theorem aux_mem_lem_2416 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} :
    (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0

private theorem aux_le_lem_1892 {ι : Type} {dep : ι → ℕ} (a : aux_sym_87 dep) : 0 ≤ aux_sym_377 p 1 a :=
  aux_le_lem_931 (fun _ => by norm_num) a

private theorem aux_mem_lem_2050 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ submoduleComapIInfDef_2 p K m v e g)
    (hg : g' ≤ g) : P ∈ submoduleComapIInfDef_2 p K m v e g' :=
  aux_iff_lem_488.2 fun I => aux_mem_lem_386 (aux_iff_lem_488.1 h I) (sub_le_sub_right hg _)

private theorem aux_mem_lem_1352 (v : Fin 3) (e : ℕ) (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) :
    P ∈ submoduleComapIInfDef_2 p K m v e 0 :=
  aux_iff_lem_488.2 fun I => aux_mem_lem_1107 _ (sub_nonpos.2 (mul_nonneg (by positivity)
    (aux_le_lem_1892 I)))

theorem aux_mem_lem_945 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ submoduleComapIInfDef_2 p K m v e g)
    (h' : P' ∈ submoduleComapIInfDef_2 p K m v e g') : P * P' ∈ submoduleComapIInfDef_2 p K m v e (g + g') := by
  classical
  refine aux_iff_lem_488.2 fun I => ?_
  rw [aux_lem_3213, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [map_mul]
  refine aux_mem_lem_386 (aux_mem_lem_82 (aux_iff_lem_488.1 h q.1) (aux_iff_lem_488.1 h' q.2)) (le_of_eq ?_)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, aux_lem_25787]
  ring

theorem aux_mem_lem_1656 {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ submoduleComapIInfDef_2 p K m v e g)
    (I : aux_sym_87 (auxDef_2553 2 (m + 1))) : D p K I P ∈ submoduleComapIInfDef_2 p K m v e (g - (e + m + 1) * aux_sym_377 p 1 I) := by
  classical
  refine aux_iff_lem_488.2 fun J => ?_
  have hJI : D p K J (D p K I P) = (D p K J * D p K I) P := rfl
  rw [hJI, coeff_sum_mem_lem_7, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (aux_mem_lem_386 (aux_iff_lem_488.1 h L) (le_of_eq ?_))
  have h_step_50472 : aux_sym_8248 p (J + I) = aux_sym_8248 p J + aux_sym_8248 p I :=
    funext fun i => by simp only [aux_sym_8248, Pi.add_apply, map_add]
  have aux_sym_8921 : aux_sym_377 p 1 L = aux_sym_377 p 1 (J + I) := by
    rw [sum_eq_lem_677, sum_eq_lem_677 1 (J + I), (Set.Finite.mem_toFinset _).1 hL, h_step_50472]
  rw [aux_sym_8921, aux_lem_25787]
  ring

theorem aux_mem_lem_1179 : (1 : AuxStruct4 K (auxDef_2553 2 (m + 1))) ∈ aux_sym_5976 p K m r l 0 s := by
  refine aux_iff_lem_707.2 ⟨fun _ => aux_sym_6652 aux_mem_lem_2416 (by simp), fun v e _ _ => ?_⟩
  rw [zero_mul]; exact aux_mem_lem_1352 v e 1

theorem aux_mem_lem_2032 (h : P ∈ aux_sym_5976 p K m r l T s) (h' : P' ∈ aux_sym_5976 p K m r l T' s) :
    P * P' ∈ aux_sym_5976 p K m r l (T + T') s := by
  obtain ⟨hd, aux_sym_6589⟩ := aux_iff_lem_707.1 h
  obtain ⟨hd', hv'⟩ := aux_iff_lem_707.1 h'
  refine aux_iff_lem_707.2 ⟨fun i => ?_, fun v e h1 h2 => ?_⟩
  · rw [add_mul]; exact aux_sym_3570 (hd i) (hd' i)
  · rw [add_mul]; exact aux_mem_lem_945 (aux_sym_6589 v e h1 h2) (hv' v e h1 h2)

theorem aux_mem_lem_893 (h : P ∈ aux_sym_5976 p K m r l T s) {I : aux_sym_87 (auxDef_2553 2 (m + 1))}
    (hI : 2 * (m + 1) * aux_sym_377 p 1 I ≤ T) : D p K I P ∈ aux_sym_5976 p K m r l T (s + 1) := by
  obtain ⟨hd, aux_sym_6589⟩ := aux_iff_lem_707.1 h
  have aux_sym_6653 := aux_le_lem_1892 (p := p) I
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have aux_sym_4786 : 0 ≤ T := le_trans (mul_nonneg (by positivity) aux_sym_6653) hI
  refine aux_iff_lem_707.2 ⟨fun i => aux_sym_6652 (aux_mem_lem_2196 I (hd i)) ?_, fun v e h1 h2 =>
    aux_mem_lem_2050 (aux_mem_lem_1656 (aux_sym_6589 v e h1 h2) I) ?_⟩
  · have : 0 ≤ aux_sym_377 p (aux_sym_5845 {i}) I := aux_le_lem_931 (fun _ => by unfold aux_sym_5845; split_ifs <;> norm_num) I
    nlinarith
  · have he : (1 : ℝ) ≤ e := Nat.one_le_cast.2 h1
    have he0 : (0 : ℝ) ≤ e := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hI) he0, mul_nonneg (mul_nonneg aux_sym_6653 (sub_nonneg.2 he)) hm0,
      mul_nonneg aux_sym_6653 (sub_nonneg.2 he), mul_nonneg (mul_nonneg aux_sym_6653 he0) hm0]

theorem aux_le_lem_1114 (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    aux_sym_5976 p K m r l T' s ≤ aux_sym_5976 p K m r l T (s + 1) := by
  intro Q hQ
  obtain ⟨h_step_2756, h_step_41411⟩ := aux_iff_lem_707.1 hQ
  refine aux_iff_lem_707.2 ⟨fun i => aux_sym_6652 (h_step_2756 i) ?_, fun v e h1 h2 => aux_mem_lem_2050 (h_step_41411 v e h1 h2) ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hT (add_nonneg hl hs)]
  · have he : (1 : ℝ) ≤ e := Nat.one_le_cast.2 h1
    nlinarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.2 he),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hT) hs) (by linarith : (0 : ℝ) ≤ e)]

private theorem aux_eq_lem_12842 (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    aux_sym_377 p 1 a = aux_sym_377 p (aux_sym_5845 {0}) a + aux_sym_377 p (aux_sym_5845 {1}) a := by
  simp [sum_eq_lem_677, Fin.sum_univ_two, aux_sym_5845]

theorem aux_le_lem_4791 : aux_sym_5976 p K m r l T s ≤ submoduleDef_45 p _ K 1 (2 * (T * (l + s))) := by
  intro Q hQ
  have hd := (aux_iff_lem_707.1 hQ).1
  refine aux_sym_6919.2 fun a ha => ?_
  have h0 := aux_sym_6919.1 (hd 0) a ha
  have h1 := aux_sym_6919.1 (hd 1) a ha
  rw [aux_eq_lem_12842 a]
  linarith

variable (p m) in
private def auxDef_6818 (v : aux_sym_384 (auxDef_2553 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem aux_lem_25494 (σ : ℤ) (t : Fin 3) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) (if t = 1 then 0 else σ) m
      (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < auxDef_2553 3 (m + 1) t := Nat.lt_succ_of_le hj
  have hc : (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K t).coeff j = X (⟨(t, j), hj'⟩ : aux_sym_384 (auxDef_2553 3 (m + 1))) := by
    simp [aux_sym_3790, hj]
    rfl
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * auxDef_6818 p m ⟨(t, j), hj'⟩ := by
    by_cases ht : t = 1 <;> simp [auxDef_6818, ht]
  rw [hc, hw]
  exact aux_sym_6310.aux_mem_lem_2527 _ _

private theorem aux_lem_10563 (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) σ m (aux_sym_3591 p K m v e i) := by
  have h0 : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) σ m (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 0) :=
    (aux_lem_25494 σ 0).aux_lem_439 (by simp)
  have h1 : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) 0 m (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1) :=
    (aux_lem_25494 σ 1).aux_lem_439 (by simp)
  have h2 : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) σ m (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2) :=
    (aux_lem_25494 σ 2).aux_lem_439 (by simp)
  have hw : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) σ m
      (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1 ^ e * aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2) :=
    ((h1.pow e).mul h2).aux_lem_439 (by ring)
  have hd : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) σ m
      (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1 ^ e * aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2 -
        aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 0) := by
    rw [sub_eq_add_neg]
    exact hw.add h0.aux_sym_191
  fin_cases v <;> fin_cases i <;> simp [aux_sym_3591, sig] <;> first | exact hw | exact h0 | exact hd

private theorem finsupp_sum_eq_lem_7 {v : Fin 3} {e : ℕ} {a : aux_sym_87 (auxDef_2553 2 (m + 1))} {c : K}
    {b : aux_sym_87 (auxDef_2553 3 (m + 1))} (hb : b ∈ (ev K _ (aux_sym_3591 p K m v e) (monomial a c)).support) :
    Finsupp.weight (auxDef_6818 p m) b = ∑ i, (aux_sym_8248 p a i : ℤ) := by
  have key : ∀ σ : ℤ, Finsupp.weight (fun v => σ * auxDef_6818 p m v) b ≤ σ * ∑ i, (aux_sym_8248 p a i : ℤ) := by
    intro σ
    refine aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 (mem_of_alg_hom_coeff_lem_2 (Q := monomial a c) (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v)
      (aux_sym_6310.aux_mono_lem_153 _) (fun c => ?_) (z := aux_sym_3591 p K m v e) (g := fun _ => σ)
      (fun i j hj => aux_lem_10563 σ v e i j (Nat.le_of_lt_succ hj)) ?_) b hb
    · rw [MvPolynomial.algebraMap_eq]
      exact aux_sym_6310.aux_mem_lem_2219 _ c
    · intro a' ha'
      obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha')
      exact le_of_eq (Finset.mul_sum _ _ _).symm
  have aux_sym_8385 : ∀ σ : ℤ, Finsupp.weight (fun v => σ * auxDef_6818 p m v) b =
      σ * Finsupp.weight (auxDef_6818 p m) b := by
    intro σ
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := key 1
  have h2 := key (-1)
  rw [aux_sym_8385] at h1 h2
  linarith

private theorem finsupp_lem_2 {v : Fin 3} {e : ℕ} {I : aux_sym_87 (auxDef_2553 2 (m + 1))}
    {b : aux_sym_87 (auxDef_2553 3 (m + 1))} (hb : b ∈ (ev K _ (aux_sym_3591 p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, aux_sym_377 p 1 a =
      (Finsupp.weight (auxDef_6818 p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + aux_sym_377 p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, aux_sym_7163⟩ := aux_eq_lem_3130 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsupp_sum_eq_lem_7 hb', sum_eq_lem_677, sum_eq_lem_677 1 I, aux_sym_7163]
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.one_apply, one_mul, auxDef_2553]
  push_cast
  ring

private theorem aux_mem_lem_1079 {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ submoduleComapIInfDef_2 p K m v e g)
    (hP : ∀ a ∈ P.support, aux_sym_377 p 1 a = γ) (hP' : ∀ a ∈ P'.support, aux_sym_377 p 1 a ≠ γ) :
    P ∈ submoduleComapIInfDef_2 p K m v e g := by
  refine aux_iff_lem_488.2 fun I => aux_iff_lem_150.2 fun b hb => ?_
  refine aux_iff_lem_150.1 (aux_iff_lem_488.1 h I) b ?_
  have h0 : (ev K _ (aux_sym_3591 p K m v e) (D p K I P')).coeff b = 0 := by
    by_contra aux_sym_8036
    obtain ⟨a', ha', e'⟩ := finsupp_lem_2 (mem_support_iff.2 aux_sym_8036)
    obtain ⟨a, ha, e⟩ := finsupp_lem_2 hb
    exact hP' a' ha' (e'.trans (e.symm.trans (hP a ha)))
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0,
    add_zero]
  exact mem_support_iff.1 hb

theorem aux_ne_zero_lem_226 (h : P ∈ aux_sym_5976 p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ aux_sym_5976 p K m r l T s ∧ P₁ ∈ submoduleDef_85 p _ K 1 γ := by
  classical
  obtain ⟨a₀, ha₀⟩ := ne_zero_iff.1 h0
  set P₁ := weightedHomogeneousComponent
    (fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => (1 : Fin 2 → ℝ) v.1.1 * aux_sym_3308 p v) (aux_sym_377 p 1 a₀) P
  have c1 : ∀ a, aux_sym_377 p 1 a = aux_sym_377 p 1 a₀ → P₁.coeff a = P.coeff a := fun a ha =>
    (coeff_weightedHomogeneousComponent _ _ _).trans (ite_eq_left ha)
  have c2 : ∀ a, aux_sym_377 p 1 a ≠ aux_sym_377 p 1 a₀ → P₁.coeff a = 0 := fun a ha =>
    (coeff_weightedHomogeneousComponent _ _ _).trans (ite_eq_right ha)
  have s1 : ∀ a ∈ P₁.support, aux_sym_377 p 1 a = aux_sym_377 p 1 a₀ ∧ a ∈ P.support := by
    intro a ha
    have aux_sym_8036 := mem_support_iff.1 ha
    by_cases hd : aux_sym_377 p 1 a = aux_sym_377 p 1 a₀
    · exact ⟨hd, mem_support_iff.2 (c1 a hd ▸ aux_sym_8036)⟩
    · exact absurd (c2 a hd) aux_sym_8036
  have s2 : ∀ a ∈ (P - P₁).support, aux_sym_377 p 1 a ≠ aux_sym_377 p 1 a₀ := by
    intro a ha hd
    rw [mem_support_iff, MvPolynomial.coeff_sub, c1 a hd, sub_self] at ha
    exact ha rfl
  obtain ⟨hd, aux_sym_6589⟩ := aux_iff_lem_707.1 h
  have hsum : P₁ + (P - P₁) = P := by ring
  refine ⟨P₁, aux_sym_377 p 1 a₀, ne_zero_iff.2 ⟨a₀, by rwa [c1 a₀ rfl]⟩, aux_iff_lem_707.2 ⟨fun i =>
    aux_sym_6919.2 fun a ha => aux_sym_6919.1 (hd i) a (s1 a ha).2, fun v e h1 h2 =>
    aux_mem_lem_1079 (by rw [hsum]; exact aux_sym_6589 v e h1 h2) (fun a ha => (s1 a ha).1) s2⟩,
    aux_iff_lem_956.2 fun a ha => (s1 a ha).1⟩

theorem aux_mem_lem_2532 (h : P ∈ submoduleDef_110 p K m r l T s δ) (h' : P' ∈ submoduleDef_110 p K m r l T' s δ') :
    P * P' ∈ submoduleDef_110 p K m r l (T + T') s (δ + δ') := by
  have hmem := Submodule.mul_mem_mul h h'
  rw [submoduleDef_110, submoduleDef_110, Submodule.span_mul_span] at hmem
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨_, ⟨P₁, h₁, A₁, hA₁, rfl⟩, _, ⟨P₂, h₂, A₂, hA₂, rfl⟩, rfl⟩
  exact ⟨P₁ * P₂, aux_mem_lem_2032 h₁ h₂, A₁ * A₂, aux_sym_3570 hA₁ hA₂, by ring⟩

theorem aux_mem_lem_922 (h : P ∈ submoduleDef_110 p K m r l T s δ) (k : ℕ) :
    P ^ k ∈ submoduleDef_110 p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, aux_mem_lem_1179, 1, aux_mem_lem_2416, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul, add_one_mul]
    exact aux_mem_lem_2532 ih h

theorem aux_le_lem_9429 (h : aux_sym_5976 p K m r l T s ≤ aux_sym_5976 p K m r l T' s') (hδ : δ ≤ δ') :
    submoduleDef_110 p K m r l T s δ ≤ submoduleDef_110 p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨P₁, h₁, A, hA, rfl⟩
  exact ⟨P₁, h h₁, A, aux_sym_6652 hA hδ, rfl⟩

end aux_sym_4249.AuxNs4096.aux_sym_9450
