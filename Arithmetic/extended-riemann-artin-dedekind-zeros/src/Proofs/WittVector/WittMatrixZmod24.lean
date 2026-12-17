module

public import Proofs.WittVector.WittPrimeFilter3
public import Proofs.Submodule.SubmoduleLinearMapZmodIff2
public import Proofs.Measure.MeasureSubmoduleLinearMapEq3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureSubmoduleLinearMap17
public import Proofs.Measure.MeasureZmodPrime104

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)
open Matrix

namespace AuxNs6405

variable {p : ℕ} [Fact p.Prime]

def aux_sym_10485 {B : Type} [Fintype B] (ν : B → ℕ) (x : B → AuxNs265 p) : AuxNs5926 p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)

def AuxNs5301 {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (AuxNs5926 p)) (M : Matrix B B (AuxNs265 p)) : Prop :=
  ∀ x : B → AuxNs265 p, aux_sym_10485 ν x ∈ C → aux_sym_10485 ν (M *ᵥ x) ∈ C

variable {B : Type} [Fintype B] {ν : B → ℕ}

theorem aux_eq_lem_1098 (hν : ν.Injective) (x : B → AuxNs265 p) (b : B) : aux_sym_10485 ν x (ν b) = x b := by
  rw [aux_sym_10485, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hν.injOn (Set.mem_univ b)]
  simp

theorem aux_eq_zero_lem_1635 (x : B → AuxNs265 p) {l : ℕ} (hl : l ∉ Set.range ν) : aux_sym_10485 ν x l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hl

theorem aux_eq_zero_lem_1968 (x : B → AuxNs265 p) {l : ℕ} (hl : ∀ b, ν b ≠ l) : aux_sym_10485 ν x l = 0 :=
  aux_eq_zero_lem_1635 x (by rintro ⟨b, rfl⟩; exact hl b rfl)

theorem aux_eq_lem_6451 (hν : ν.Injective) {w : AuxNs5926 p} {x : B → AuxNs265 p} (h : ∀ b, w (ν b) = x b)
    (h' : ∀ l ∉ Set.range ν, w l = 0) : w = aux_sym_10485 ν x := by
  ext l
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨b, rfl⟩ := hl
    rw [h, aux_eq_lem_1098 hν]
  · rw [h' l hl, aux_eq_zero_lem_1635 x hl]

theorem aux_eq_lem_15243 {m : ℕ} (a : aux_sym_7019 p m) (l : ℕ) : auxDef_546 a l = ((a l).val : AuxNs265 p) := by
  simp [auxDef_546]

theorem finsupp_eq_of_zmod_lem_5 {m : ℕ} (l : ℕ) (c : ZMod (p ^ (m + 1))) :
    auxDef_546 (Finsupp.single l c) = Finsupp.single l (c.val : AuxNs265 p) := by
  ext k
  rw [aux_eq_lem_15243]
  by_cases h : l = k <;> simp [h]

theorem finsupp_eq_lem_154 {m : ℕ} (l : ℕ) : auxDef_546 (aux_sym_253 l : aux_sym_7019 p m) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  rw [finsupp_eq_of_zmod_lem_5, ZMod.val_one, Nat.cast_one]

theorem aux_eq_lem_1240 {m : ℕ} (j : ℕ) (u : aux_sym_7019 p m) (w : AuxNs5926 p) :
    sumDef_236 (aux_sym_6009 j u) w = w + w j • auxDef_546 (u.erase j) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  have key : ∀ l, auxDef_546 ((aux_sym_6009 j u).1 (aux_sym_253 l)) =
      Finsupp.single l 1 + if l = j then auxDef_546 (u.erase j) else 0 := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simp only [aux_eq_lem_10008, ↓reduceIte]
      ext k
      rw [aux_eq_lem_15243, Finsupp.add_apply, Finsupp.add_apply, aux_eq_lem_15243]
      rcases eq_or_ne k l with rfl | hk
      · simp [ZMod.val_one]
      · simp [Ne.symm hk]
    · simp only [aux_eq_lem_6405 u hl, hl, ↓reduceIte, add_zero, finsupp_eq_lem_154]
  unfold sumDef_236
  simp_rw [key, smul_add, smul_ite, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_add, Finsupp.sum_single, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]

theorem aux_lem_17626 {m : ℕ} (c : ℤ) :
    (p : AuxNs265 p) ^ (m + 1) ∣ (((c : ZMod (p ^ (m + 1))).val : ℕ) : AuxNs265 p) - (c : AuxNs265 p) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((c : ZMod (p ^ (m + 1))).val : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  simpa using (Int.castRingHom (AuxNs265 p)).map_dvd h

omit [Fact p.Prime] in
theorem aux_eq_lem_2109 {m j f : ℕ} {u : aux_sym_7019 p m} (hu : u f = 0) : aux_sym_192 (aux_sym_6009 j u) (hyp 1 f) = hyp 1 f :=
  aux_eq_lem_7756 fun v => by
    rw [aux_iff_lem_1533, aux_iff_lem_1533, aux_eq_lem_14912, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply]
    split_ifs <;> simp [hu]

theorem aux_eq_lem_11183 [DecidableEq B] (a b : B) (c : AuxNs265 p) (x : B → AuxNs265 p) (k : B) :
    (transvection a b c *ᵥ x) k = x k + if k = a then c * x b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply, Pi.zero_apply]

variable {m : ℕ} {F : Finset ℕ} {C : Set (AuxNs5926 p)}

theorem of_matrix_lem_94 (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : AuxNs5926 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.aux_decl_141 (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (AuxNs265 p)} (hgh : ∀ a b, (p : AuxNs265 p) ^ (m + 1) ∣ g a b - h a b) (hg : AuxNs5301 ν C g) :
    AuxNs5301 ν C h := by
  intro x hx
  refine hcong _ _ (hg x hx) (fun f hf => aux_eq_zero_lem_1968 _ (hF f hf))
    (fun f hf => aux_eq_zero_lem_1968 _ (hF f hf)) fun l => ?_
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨k, rfl⟩ := hl
    rw [aux_eq_lem_1098 hν, aux_eq_lem_1098 hν]
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun c _ => (hgh k c).mul_right _
  · rw [aux_eq_zero_lem_1635 _ hl, aux_eq_zero_lem_1635 _ hl, sub_zero]
    exact dvd_zero _

theorem aux_lem_1039 [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : AuxNs5926 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.aux_decl_141 (m + 1) v' → v' ∈ C)
    (aux_sym_4717 : ∀ (g : aux_sym_2902 p m) (v : AuxNs5926 p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (aux_sym_253 f) = aux_sym_253 f ∧ aux_sym_192 g (hyp 1 f) = hyp 1 f) → sumDef_236 g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : AuxNs5301 ν C (transvection a b (c : AuxNs265 p)) := by
  intro x hx
  have aux_sym_8036 : ν a ≠ ν b := hν.ne hab
  have h_step_17180 : ∀ f ∈ F, aux_sym_10485 ν x f = 0 := fun f hf => aux_eq_zero_lem_1968 _ (hF f hf)
  have hm := aux_sym_4717 (aux_sym_6009 (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx h_step_17180 fun f hf =>
    ⟨aux_eq_lem_6405 _ (hF f hf b).symm, aux_eq_lem_2109 (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [aux_eq_lem_1240, Finsupp.erase_single_ne aux_sym_8036.symm, finsupp_eq_of_zmod_lem_5, aux_eq_lem_1098 hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => aux_eq_zero_lem_1968 _ (hF f hf)) fun l => ?_
  · simp [h_step_17180 f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [aux_eq_lem_1098 hν, aux_eq_lem_11183, Finsupp.add_apply, aux_eq_lem_1098 hν, Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : AuxNs265 p),
          ← mul_sub]
        exact (aux_lem_17626 c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, aux_eq_zero_lem_1635 _ hl, aux_eq_zero_lem_1635 _ hl, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp

theorem witt_lem_13 [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (aux_sym_3318 : ∀ (a : ℕ) (t : (aux_sym_7932 p)ˣ) (v : AuxNs5926 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : aux_sym_7932 p) * v a) ∈ C) (a : B) (t : (aux_sym_7932 p)ˣ) :
    AuxNs5301 ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : aux_sym_7932 p)))) := by
  intro x hx
  have hs := aux_sym_3318 (ν a) t _ hx (fun f hf => aux_eq_zero_lem_1968 _ (hF f hf)) fun h => hF _ h a rfl
  convert hs using 1
  symm
  refine aux_eq_lem_6451 hν (fun k => ?_) fun l hl => ?_
  · rw [Finsupp.update_apply, mulVec_diagonal, aux_eq_lem_1098 hν, aux_eq_lem_1098 hν]
    by_cases hk : k = a
    · subst hk
      simp
    · simp [hν.ne hk, Function.update_of_ne hk]
  · have hla : l ≠ ν a := by rintro rfl; exact hl ⟨a, rfl⟩
    simp [Finsupp.update_apply, hla, aux_eq_zero_lem_1635 _ hl]

end AuxNs6405

open AuxNs6405 in
theorem aux_lem_30908 : AuxNs6405 := by
  intro h_step_31911 h_step_45528 p _ m F C hint hcong aux_sym_4717 aux_sym_3318 v aux_sym_6589 h_step_28090
  classical
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F ∪ v.support)
  have heF : e ∉ F := fun h => he (Finset.mem_union_left _ h)
  have aux_sym_398 : v e = 0 := Finsupp.notMem_support_iff.1 fun h => he (Finset.mem_union_right _ h)
  let ν : Option v.support → ℕ := fun o => o.elim e Subtype.val
  have hν : ν.Injective := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (Finsupp.mem_support_iff.1 hb ((show b = e from h.symm) ▸ aux_sym_398)).elim
    · exact (Finsupp.mem_support_iff.1 ha ((show a = e from h) ▸ aux_sym_398)).elim
    · exact congrArg some (Subtype.ext h)
  have hF : ∀ f ∈ F, ∀ b, ν b ≠ f := by
    rintro f hf (_ | ⟨a, ha⟩) rfl
    · exact heF hf
    · exact Finsupp.mem_support_iff.1 ha (h_step_28090 _ hf)
  let w : Matrix Unit v.support (AuxNs265 p) := fun _ l => v l
  have hw : AuxNs564 w := by
    obtain ⟨aux_sym_7933, h_step_17229⟩ := aux_sym_6589
    rw [AuxNs564, linearIndependent_unique_iff]
    intro h
    have h0 := congrFun h ⟨aux_sym_7933, Finsupp.mem_support_iff.2 h_step_17229.ne_zero⟩
    exact (h_step_17229.map WittVector.constantCoeff).ne_zero (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, aux_sym_10077⟩ := h_step_45528 p v.support Unit w hw
  have hQ := (h_step_31911 p (m + 1) (Option v.support) (AuxNs5301 ν C)
    (fun a b c hab => aux_lem_1039 hν hF hcong aux_sym_4717 hab c) (fun a t => witt_lem_13 hν hF aux_sym_3318 a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
    (fun g h hgh hg => of_matrix_lem_94 hν hF hcong hgh hg)).2 gᵀ (by rw [det_transpose, hg])
  set r : Option v.support := some (i ())
  have hbasis : aux_sym_10485 ν (Pi.single r 1) ∈ C := by
    have hmem := hint (aux_sym_253 (ν r)) ⟨aux_sym_6844 p m 0 (ν r), by simp [aux_sym_1256.aux_sym_53, aux_eq_lem_14409]⟩
      fun f hf => Finsupp.single_eq_of_ne (hF f hf r).symm
    rw [finsupp_eq_lem_154] at hmem
    convert hmem using 1
    symm
    refine aux_eq_lem_6451 hν (fun k => ?_) fun l hl => ?_
    · by_cases hk : k = r
      · subst hk
        simp
      · rw [Finsupp.single_eq_of_ne (hν.ne hk), Pi.single_eq_of_ne hk]
    · exact Finsupp.single_eq_of_ne fun h => hl ⟨r, h.symm⟩
  convert hQ _ hbasis using 1
  rw [mulVec_single_one]
  refine aux_eq_lem_6451 hν (fun k => ?_) fun l hl => ?_
  · rcases k with _ | l
    · simp [ν, aux_sym_398, r, (aux_sym_10077 ()).1]
    · simp [ν, r, (aux_sym_10077 ()).2, w]
  · by_contra h
    exact hl ⟨some ⟨l, Finsupp.mem_support_iff.2 h⟩, rfl⟩

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
