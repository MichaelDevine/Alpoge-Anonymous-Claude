import Proofs.WittVector.WittNumberFieldPlace27
import Proofs.WittVector.WittMvpolyRingHomEq22
import Proofs.WittVector.WittMvpolyMatrix79

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

namespace AuxNs6505

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def aux_sym_6013 {ι : Type} (l : ι) (v : aux_sym_384 fun _ : Fin 1 => m + 1) : aux_sym_384 fun _ : ι => m + 1 :=
  ⟨(l, v.1.2), v.2⟩

lemma aux_injective_lem_373 {ι : Type} (l : ι) : Function.Injective (aux_sym_6013 (m := m) l) := by
  intro v w h
  have h' := congrArg (fun z => z.1.2) h
  apply Subtype.ext
  exact Prod.ext (Subsingleton.elim _ _) h'

def aux_decl_284 {ι : Type} (l : ι) (b : aux_sym_87 fun _ : ι => m + 1) : aux_sym_87 fun _ : Fin 1 => m + 1 :=
  Finsupp.comapDomain (aux_sym_6013 l) b (aux_injective_lem_373 l).injOn

def auxDef_1233 {ι : Type} [DecidableEq ι] (l : ι) (b : aux_sym_87 fun _ : ι => m + 1) :
    aux_sym_87 fun _ : ι => m + 1 :=
  b.filter fun v => v.1.1 ≠ l

def aux_sym_3754 {ι : Type} [DecidableEq ι] (l : ι) (v : aux_sym_384 fun _ : ι => m + 1) : ℕ :=
  if v.1.1 = l then 0 else p ^ v.1.2

def coeffSumDef_8 {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : aux_sym_87 fun _ : ι => m + 1)
    (Q : AuxNs536 K (m + 1) ι) : AuxNs536 K (m + 1) (Fin 1) :=
  ∑ b ∈ Q.support.filter (fun b => auxDef_1233 l b = α), monomial (aux_decl_284 l b) (Q.coeff b)

lemma finsupp_eq_lem_90 {ι : Type} [DecidableEq ι] (l : ι)
    (b : aux_sym_87 fun _ : ι => m + 1) : Finsupp.mapDomain (aux_sym_6013 l) (aux_decl_284 l b) + auxDef_1233 l b = b := by
  ext v
  rw [Finsupp.add_apply]
  by_cases aux_sym_6589 : v.1.1 = l
  · rw [auxDef_1233, Finsupp.filter_apply]
    simp only [ne_eq, aux_sym_6589, not_true_eq_false, ↓reduceIte, add_zero]
    let w : aux_sym_384 fun _ : Fin 1 => m + 1 := ⟨((0 : Fin 1), v.1.2), v.2⟩
    have hw : aux_sym_6013 l w = v := Subtype.ext (Prod.ext aux_sym_6589.symm rfl)
    rw [← hw, Finsupp.mapDomain_apply_of_injective (aux_injective_lem_373 l), aux_decl_284,
        Finsupp.comapDomain_apply]
  · rw [auxDef_1233, Finsupp.filter_apply]
    simp only [ne_eq, aux_sym_6589, not_false_eq_true, ↓reduceIte]
    rw [Finsupp.mapDomain_of_notMem_range, zero_add]
    rintro ⟨w, rfl⟩
    exact aux_sym_6589 rfl

omit [Fact p.Prime] in
lemma aux_eq_lem_7971 {ι : Type} [DecidableEq ι] (a b : aux_sym_87 fun _ : ι => m + 1) (i : ι) :
    aux_sym_8248 p (a + b) i = aux_sym_8248 p a i + aux_sym_8248 p b i := by
  unfold aux_sym_8248
  exact map_add _ a b

omit [Fact p.Prime] in
lemma finsupp_eq_lem_54 {ι : Type} [DecidableEq ι] (l : ι)
    (I : aux_sym_87 fun _ : Fin 1 => m + 1) (i : ι) :
    aux_sym_8248 p (Finsupp.mapDomain (aux_sym_6013 l) I) i = if i = l then aux_sym_8248 p I 0 else 0 := by
  unfold aux_sym_8248
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
    split_ifs <;> simp
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
    · by_cases h : i = l
      · subst h
        simp [aux_sym_6013, Subsingleton.elim v.1.1 0]
      · simp [aux_sym_6013, h, Ne.symm h]
    · simp
    · simp

omit [Fact p.Prime] in
lemma aux_eq_zero_lem_1087 {ι : Type} [DecidableEq ι] (l : ι) (b : aux_sym_87 fun _ : ι => m + 1) :
    aux_sym_8248 p (auxDef_1233 l b) l = 0 := by
  unfold aux_sym_8248
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v aux_sym_6589 => ?_
  rw [auxDef_1233, Finsupp.support_filter, Finset.mem_filter] at aux_sym_6589
  simp [aux_sym_6589.2]

omit [Fact p.Prime] in
lemma aux_eq_lem_1540 {ι : Type} [DecidableEq ι] (l : ι) (b : aux_sym_87 fun _ : ι => m + 1)
    {i : ι} (hi : i ≠ l) : aux_sym_8248 p (auxDef_1233 l b) i = aux_sym_8248 p b i := by
  have h := congrArg (fun a => aux_sym_8248 p a i) (finsupp_eq_lem_90 l b)
  simp only [aux_eq_lem_7971, finsupp_eq_lem_54, hi, ↓reduceIte, zero_add] at h
  exact h

lemma finsupp_eq_zero_lem_4 {σ : Type} (w : σ → ℕ) (f : σ →₀ ℕ)
    (h : ∀ v ∈ f.support, w v = 0) : Finsupp.weight w f = 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v aux_sym_6589 => by rw [h v aux_sym_6589, smul_zero]

omit [Fact p.Prime] in
lemma aux_eq_zero_lem_1050 {ι : Type} [DecidableEq ι] (a : aux_sym_87 fun _ : ι => m + 1) (i : ι)
    (h : ∀ v ∈ a.support, v.1.1 ≠ i) : aux_sym_8248 p a i = 0 := by
  unfold aux_sym_8248
  exact finsupp_eq_zero_lem_4 _ _ fun v aux_sym_6589 => if_neg (h v aux_sym_6589)

lemma aux_eq_zero_lem_607 {ι : Type} [DecidableEq ι] (a : aux_sym_87 fun _ : ι => m + 1)
    (h : ∀ i, aux_sym_8248 p a i = 0) : a = 0 := by
  ext v
  have h1 := AuxNs4217.aux_le_lem_8309 (p := p) a v
  rw [h] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'

lemma aux_eq_lem_6570 {K ι : Type} [Field K] [DecidableEq ι]
    {q r a : aux_sym_87 fun _ : ι => m + 1} {c : K} (ha : a ∈ (D p K q (monomial r c)).support) :
    aux_sym_8248 p r = aux_sym_8248 p a + aux_sym_8248 p q := by
  obtain ⟨b, hb, h⟩ := aux_eq_lem_3130 ha
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)] at h
  exact h

lemma aux_eq_zero_lem_127 {K ι : Type} [Field K] [DecidableEq ι]
    {q r : aux_sym_87 fun _ : ι => m + 1} {c : K} (hD : D p K q (monomial r c) ≠ 0) {i : ι}
    (hr : aux_sym_8248 p r i = 0) (v : aux_sym_384 fun _ : ι => m + 1) (aux_sym_6589 : v.1.1 = i) : q v = 0 := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  have h := congrFun (aux_eq_lem_6570 ha) i
  simp only [Pi.add_apply] at h
  have hq : aux_sym_8248 p q v.1.1 = 0 := by rw [aux_sym_6589]; omega
  have h1 := AuxNs4217.aux_le_lem_8309 (p := p) q v
  rw [hq] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'

lemma finsupp_eq_zero_lem_7 {ι : Type} [DecidableEq ι] (l : ι)
    (r : aux_sym_87 fun _ : Fin 1 => m + 1) {i : ι} (hi : i ≠ l) :
    aux_sym_8248 p (Finsupp.mapDomain (aux_sym_6013 l) r) i = 0 := by
  refine aux_eq_zero_lem_1050 _ _ fun v aux_sym_6589 => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support aux_sym_6589)
  exact fun h => hi (h ▸ rfl)

lemma aux_eq_zero_lem_1676 {ι : Type} [DecidableEq ι] (l : ι) (b : aux_sym_87 fun _ : ι => m + 1) :
    aux_sym_8248 p (auxDef_1233 l b) l = 0 := by
  refine aux_eq_zero_lem_1050 _ _ fun v aux_sym_6589 => ?_
  unfold auxDef_1233 at aux_sym_6589
  rw [Finsupp.support_filter, Finset.mem_filter] at aux_sym_6589
  exact aux_sym_6589.2

lemma aux_eq_lem_16516 {ι : Type} [DecidableEq ι] (l : ι) (b : aux_sym_87 fun _ : ι => m + 1) {i : ι}
    (hi : i ≠ l) : aux_sym_8248 p (auxDef_1233 l b) i = aux_sym_8248 p b i := by
  have e := Finsupp.filter_add_filter_not b fun v : aux_sym_384 (fun _ : ι => m + 1) => v.1.1 ≠ l
  have h0 : aux_sym_8248 p (b.filter fun v => ¬ v.1.1 ≠ l) i = 0 := by
    refine aux_eq_zero_lem_1050 _ _ fun v aux_sym_6589 => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at aux_sym_6589
    intro h
    exact aux_sym_6589.2 (h ▸ hi)
  conv_rhs => rw [← e]
  unfold aux_sym_8248 at h0 ⊢
  rw [map_add, h0, add_zero]
  rfl

omit [Fact p.Prime] in
lemma finset_finsupp_eq_lem_4 {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (f : aux_sym_87 fun _ : ι => m + 1) :
    Finsupp.weight (aux_sym_3754 (p := p) l) f = ∑ i ∈ Finset.univ.erase l, aux_sym_8248 p f i := by
  rw [AuxNs4217.finsupp_sum_lem]
  refine congrArg (fun w => Finsupp.weight w f) (funext fun v => ?_)
  by_cases h : v.1.1 = l <;> simp [aux_sym_3754, h]

lemma eq_of_finsupp_lem_5 {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (l : ι)
    (α b : aux_sym_87 fun _ : ι => m + 1)
    (hα : Finsupp.weight (aux_sym_3754 (p := p) l) b ≤ Finsupp.weight (aux_sym_3754 (p := p) l) α)
    (h_step_13320 : ∀ v : aux_sym_384 (fun _ : ι => m + 1), v.1.1 = l → α v = 0) :
    D p K α (monomial (auxDef_1233 l b) (1 : K)) = C (if auxDef_1233 l b = α then 1 else 0) := by
  have h_step_53940 : aux_sym_8248 p α l = 0 := aux_eq_zero_lem_1050 _ _ fun v aux_sym_6589 h => (Finsupp.mem_support_iff.mp aux_sym_6589) (h_step_13320 v h)
  have aux_sym_6647 : ∀ a ∈ (D p K α (monomial (auxDef_1233 l b) (1 : K))).support, a = 0 := by
    intro a ha
    have h := aux_eq_lem_6570 ha
    have hl : aux_sym_8248 p a l = 0 := by
      have := congrFun h l
      simp only [Pi.add_apply, aux_eq_zero_lem_1676] at this
      omega
    have hsum : ∑ i ∈ Finset.univ.erase l, aux_sym_8248 p (auxDef_1233 l b) i =
        ∑ i ∈ Finset.univ.erase l, aux_sym_8248 p a i + ∑ i ∈ Finset.univ.erase l, aux_sym_8248 p α i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => congrFun h i
    have hb : ∑ i ∈ Finset.univ.erase l, aux_sym_8248 p (auxDef_1233 l b) i = ∑ i ∈ Finset.univ.erase l, aux_sym_8248 p b i :=
      Finset.sum_congr rfl fun i hi => aux_eq_lem_16516 l b (Finset.ne_of_mem_erase hi)
    rw [finset_finsupp_eq_lem_4, finset_finsupp_eq_lem_4] at hα
    have h0 : ∑ i ∈ Finset.univ.erase l, aux_sym_8248 p a i = 0 := by omega
    refine aux_eq_zero_lem_607 (p := p) a fun i => ?_
    by_cases hi : i = l
    · rw [hi]; exact hl
    · exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  ext n
  rw [coeff_C]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, ← constantCoeff_eq, coeff_eq_lem_158, coeff_monomial]
  · rw [if_neg (Ne.symm hn)]
    by_contra aux_sym_8036
    exact hn (aux_sym_6647 n (mem_support_iff.mpr aux_sym_8036))

lemma aux_eq_lem_14232 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : aux_sym_3628 p ι S) (g : AuxNs536 K (m + 1) (Fin 1)) :
    shift p m x (rename (aux_sym_6013 l) g) = rename (aux_sym_6013 l) (shift p m (fun _ => x l) g) := by
  unfold shift ev
  rw [aeval_rename]
  have h := MvPolynomial.comp_aeval (R := K)
    (fun v : aux_sym_384 (fun _ : Fin 1 => m + 1) =>
      (((aux_sym_3628.map (C : S →+* AuxStruct4 S fun _ : Fin 1 => m + 1) (fun _ : Fin 1 => x l) +
        aux_sym_3790 p (fun _ : Fin 1 => m + 1) S : aux_sym_3628 p (Fin 1) (AuxStruct4 S fun _ : Fin 1 => m + 1)) v.1.1).coeff
          v.1.2))
    ((rename (aux_sym_6013 (m := m) l) : AuxStruct4 S (fun _ : Fin 1 => m + 1) →ₐ[S] AuxStruct4 S fun _ : ι =>
        m + 1).restrictScalars K)
  have h2 := congrArg (fun φ => φ g) h
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h2
  rw [h2]
  refine congrArg (fun f => aeval f g) (funext fun v => ?_)
  change (WittVector.map (C : S →+* AuxStruct4 S fun _ : ι => m + 1) (x l) +
      aux_sym_3790 p (fun _ : ι => m + 1) S l).coeff v.1.2 =
    rename (aux_sym_6013 l) ((WittVector.map (C : S →+* AuxStruct4 S fun _ : Fin 1 => m + 1) (x l) +
      aux_sym_3790 p (fun _ : Fin 1 => m + 1) S v.1.1).coeff v.1.2)
  have hw := WittVector.map_coeff (p := p)
    ((rename (aux_sym_6013 (m := m) l) : AuxStruct4 S (fun _ : Fin 1 => m + 1) →ₐ[S] AuxStruct4 S fun _ : ι => m + 1) :
      AuxStruct4 S (fun _ : Fin 1 => m + 1) →+* AuxStruct4 S fun _ : ι => m + 1)
    (WittVector.map (C : S →+* AuxStruct4 S fun _ : Fin 1 => m + 1) (x l) +
      aux_sym_3790 p (fun _ : Fin 1 => m + 1) S v.1.1) v.1.2
  simp only [RingHom.coe_coe] at hw
  rw [← hw, map_add]
  congr 2
  · refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  · refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk]
    split_ifs with hn
    · simp only [RingHom.coe_coe]
      erw [rename_X]
      rfl
    · simp

lemma finsupp_lem_32 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : aux_sym_3628 p ι S) (g : AuxNs536 K (m + 1) (Fin 1)) (I : aux_sym_87 fun _ : Fin 1 => m + 1) :
    ev K _ x (D p K (Finsupp.mapDomain (aux_sym_6013 l) I) (rename (aux_sym_6013 l) g)) =
      ev K _ (fun _ => x l) (D p K I g) := by
  rw [← AuxNs4217.aux_lem_10760, ← AuxNs4217.aux_lem_10760, aux_eq_lem_14232,
    coeff_rename_mapDomain _ (aux_injective_lem_373 l)]

lemma finsupp_eq_lem_103 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : aux_sym_3628 p ι S) (α b : aux_sym_87 fun _ : ι => m + 1)
    (hα : Finsupp.weight (aux_sym_3754 (p := p) l) b ≤ Finsupp.weight (aux_sym_3754 (p := p) l) α)
    (h_step_13320 : ∀ v : aux_sym_384 (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : aux_sym_87 fun _ : Fin 1 => m + 1) (c : K) :
    ev K _ x (D p K (Finsupp.mapDomain (aux_sym_6013 l) I + α) (monomial b c)) =
      if auxDef_1233 l b = α then ev K _ (fun _ => x l) (D p K I (monomial (aux_decl_284 l b) c)) else 0 := by
  have hb : monomial b c =
      monomial (Finsupp.mapDomain (aux_sym_6013 l) (aux_decl_284 l b)) c * monomial (auxDef_1233 l b) (1 : K) := by
    rw [monomial_mul_monomial, mul_one, finsupp_eq_lem_90]
  have hq : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (aux_sym_6013 l) I + α),
      q ≠ (Finsupp.mapDomain (aux_sym_6013 l) I, α) →
        D p K q.1 (monomial (Finsupp.mapDomain (aux_sym_6013 l) (aux_decl_284 l b)) c) *
          D p K q.2 (monomial (auxDef_1233 l b) (1 : K)) = 0 := by
    intro q hq aux_sym_8036
    by_contra h0
    have h1 := left_ne_zero_of_mul h0
    have h2 := right_ne_zero_of_mul h0
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    apply aux_sym_8036
    refine Prod.ext (Finsupp.ext fun v => ?_) (Finsupp.ext fun v => ?_) <;>
    · have e := DFunLike.congr_fun hsum v
      simp only [Finsupp.coe_add, Pi.add_apply] at e
      by_cases aux_sym_6589 : v.1.1 = l
      · have h3 := aux_eq_zero_lem_127 h2 (aux_eq_zero_lem_1676 l b) v aux_sym_6589
        have h4 := h_step_13320 v aux_sym_6589
        simp only
        omega
      · have h3 := aux_eq_zero_lem_127 h1 (finsupp_eq_zero_lem_7 l (aux_decl_284 l b) (Ne.symm
          (Ne.symm aux_sym_6589))) v rfl
        have h4 : Finsupp.mapDomain (aux_sym_6013 l) I v = 0 := by
          refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨w, hw⟩ => aux_sym_6589 ?_
          rw [← hw]; rfl
        simp only
        omega
  have hmem : (Finsupp.mapDomain (aux_sym_6013 l) I, α) ∈
      Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (aux_sym_6013 l) I + α) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hr : monomial (Finsupp.mapDomain (aux_sym_6013 l) (aux_decl_284 l b)) c =
      rename (aux_sym_6013 l) (monomial (aux_decl_284 l b) c) := (rename_monomial _ _ _).symm
  rw [hb, aux_lem_3213, Finset.sum_eq_single (Finsupp.mapDomain (aux_sym_6013 l) I, α) hq
      (fun h => absurd hmem h)]
  rw [eq_of_finsupp_lem_5 l α b hα h_step_13320, map_mul, hr, finsupp_lem_32]
  split_ifs <;> simp only [C_1, C_0, map_one, map_zero, mul_one, mul_zero]

lemma finsupp_lem {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : aux_sym_3628 p ι S) (Q : AuxNs536 K (m + 1) ι) (α : aux_sym_87 fun _ : ι => m + 1)
    (hα : ∀ b ∈ Q.support, Finsupp.weight (aux_sym_3754 (p := p) l) b ≤
      Finsupp.weight (aux_sym_3754 (p := p) l) α)
          (h_step_13320 : ∀ v : aux_sym_384 (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : aux_sym_87 fun _ : Fin 1 => m + 1) :
    ev K _ (fun _ => x l) (D p K I (coeffSumDef_8 l α Q)) =
      ev K _ x (D p K (Finsupp.mapDomain (aux_sym_6013 l) I + α) Q) := by
  conv_rhs => rw [Q.as_sum]
  rw [coeffSumDef_8, map_sum, map_sum, map_sum, map_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b hb => (finsupp_eq_lem_103 l x α b (hα b hb) h_step_13320 I _).symm

lemma aux_ne_zero_lem_473 {K ι : Type} [Field K] [DecidableEq ι] (l : ι)
    (Q : AuxNs536 K (m + 1) ι) {b : aux_sym_87 fun _ : ι => m + 1} (hb : b ∈ Q.support) :
    coeffSumDef_8 l (auxDef_1233 l b) Q ≠ 0 := by
  intro h
  have hc := congrArg (fun P : AuxNs536 K (m + 1) (Fin 1) => P.coeff (aux_decl_284 l b)) h
  simp only [coeffSumDef_8, coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
  rw [Finset.sum_eq_single b] at hc
  · simp only [coeff_monomial, ↓reduceIte] at hc
    exact (mem_support_iff.mp hb) hc
  · intro b' hb' aux_sym_8036
    rw [coeff_monomial, ite_eq_right_iff]
    intro hr
    refine absurd ?_ aux_sym_8036
    rw [Finset.mem_filter] at hb'
    rw [← finsupp_eq_lem_90 l b', ← finsupp_eq_lem_90 l b, hr, hb'.2]
  · intro aux_sym_9715
    exact absurd (Finset.mem_filter.mpr ⟨hb, rfl⟩ :
      b ∈ Q.support.filter (fun b' => auxDef_1233 l b' = auxDef_1233 l b)) aux_sym_9715

omit [Fact p.Prime] in
lemma aux_le_lem_8921 {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : aux_sym_87 fun _ : ι => m + 1)
    (Q : AuxNs536 K (m + 1) ι) {d : ℕ} (hd : ∀ a ∈ Q.support, ∀ i, aux_sym_8248 p a i ≤ d * p ^ m) :
    ∀ a ∈ (coeffSumDef_8 l α Q).support, aux_sym_8248 p a 0 ≤ d * p ^ m := by
  classical
  intro a ha
  rw [coeffSumDef_8] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  have hab' := support_monomial_subset hab
  rw [Finset.mem_singleton] at hab'
  subst hab'
  have h_step_53993 := (Finset.mem_filter.mp hb).1
  have h := congrArg (fun a => aux_sym_8248 p a l) (finsupp_eq_lem_90 l b)
  simp only [aux_eq_lem_7971, finsupp_eq_lem_54, ↓reduceIte] at h
  have := hd b h_step_53993 l
  omega

lemma card_finsupp_le_lem {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (I : aux_sym_87 fun _ : Fin 1 => m + 1) (b : aux_sym_87 fun _ : ι => m + 1) {d : ℕ}
    (hb : ∀ i, aux_sym_8248 p b i ≤ d * p ^ m) :
    aux_sym_377 p (1 : ι → ℝ) (Finsupp.mapDomain (aux_sym_6013 l) I + auxDef_1233 l b) ≤
      aux_sym_377 p (1 : Fin 1 → ℝ) I + ((card ι - 1) * d : ℕ) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  rw [aux_sym_5167.V.AuxNs391.AuxNs4217.sum_eq_lem_677, aux_sym_5167.V.AuxNs391.AuxNs4217.sum_eq_lem_677, Fin.sum_univ_one]
  have hl : l ∈ Finset.univ := Finset.mem_univ l
  have hsum : ∑ i, aux_sym_8248 p (Finsupp.mapDomain (aux_sym_6013 l) I + auxDef_1233 l b) i =
      aux_sym_8248 p I 0 + ∑ i ∈ Finset.univ.erase l, aux_sym_8248 p b i := by
    rw [← Finset.add_sum_erase _ _ hl, aux_eq_lem_7971, finsupp_eq_lem_54, aux_eq_zero_lem_1087]
    simp only [↓reduceIte, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.ne_of_mem_erase hi
    rw [aux_eq_lem_7971, finsupp_eq_lem_54, aux_eq_lem_1540 l b hi']
    simp only [hi', ↓reduceIte, zero_add]
  have hle : ∑ i ∈ Finset.univ.erase l, aux_sym_8248 p b i ≤ (card ι - 1) * d * p ^ m := by
    calc ∑ i ∈ Finset.univ.erase l, aux_sym_8248 p b i ≤ ∑ _i ∈ Finset.univ.erase l, d * p ^ m :=
          Finset.sum_le_sum fun i _ => hb i
      _ = (card ι - 1) * d * p ^ m := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hl, Finset.card_univ, smul_eq_mul,
            mul_assoc]
  rw [hsum, Nat.cast_add, add_div]
  have h2 : ((∑ i ∈ Finset.univ.erase l, aux_sym_8248 p b i : ℕ) : ℝ) / (p : ℝ) ^ m ≤
      (((card ι - 1) * d : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hle
  linarith

end AuxNs6505

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

namespace AuxNs4319

theorem sum_eq_lem_612 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : aux_sym_87 dep) :
    ∑ l, aux_sym_8248 p b l = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem aux_lem_15331 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : aux_sym_87 fun _ : ι => m + 1) : aux_sym_377 p 1 b = ((∑ l, aux_sym_8248 p b l : ℕ) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_eq_lem_612]
  simp only [aux_sym_377, aux_sym_3308, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end AuxNs4319

theorem aux_lem_1136 : AuxNs4319 := by
  intro p _ m K ι _ _ _ P d h
  rw [submoduleDef_45, mem_restrictSupport_iff]
  intro b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  show aux_sym_377 p 1 b ≤ d
  rw [AuxNs4319.aux_lem_15331, div_le_iff₀ hp]
  exact_mod_cast h b hb

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249.AuxNs4096.aux_sym_9450

namespace AuxNs2076

private theorem finsupp_sum_lem {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (b : aux_sym_87 dep) :
    ∑ l, aux_sym_8248 p b l = Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) b := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

end AuxNs2076

open AuxNs2076 in
theorem aux_lem_29130 : AuxNs2076 := by
  intro p hp m ι _ _ I
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [finsupp_sum_lem]
  simp only [aux_sym_377, aux_sym_3308, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
      one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391

theorem aux_lem_797 : primeDef_176 := by
  intro p _ m K ι _ _ Q D k k' e ε N hk hQ
  obtain ⟨R, hR, aux_sym_4336⟩ := hQ
  refine ⟨R, aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hR a ha).trans (by exact_mod_cast hk), aux_sym_4336⟩

end aux_sym_5167.AuxNs1036

end
