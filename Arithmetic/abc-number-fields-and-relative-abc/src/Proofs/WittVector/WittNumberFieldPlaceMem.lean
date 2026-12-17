import Proofs.WittVector.WittNumberFieldPlace26
import Proofs.NumberField.NumberFieldMvpolyFinrankEq21
import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq2
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.NumberField.NumberFieldFinrankRingHomLe3
import Proofs.WittVector.WittNumberFieldPlaceEqZero
import Proofs.NumberField.NumberFieldPlaceFinrankLe92

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

namespace AuxNs2723
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem aux_sym_3449 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : AuxNs536 K n ι} (h : A ∈ submoduleDef_45 p _ K ω x)
    (hxy : x ≤ y) :
    A ∈ submoduleDef_45 p _ K ω y := aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hxy

theorem prod_mem_lem_31 {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → AuxNs536 K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ submoduleDef_45 p _ K ω (d i)) : ∏ i ∈ s, A i ∈ submoduleDef_45 p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact aux_sym_3570 (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem prod_mem_lem_11 {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → AuxNs536 K n ι)
    (h : ∀ j, A j ∈ submoduleDef_45 p _ K ω γ) : ∏ j, A j ∈ submoduleDef_45 p _ K ω (a * γ) := by
  have := prod_mem_lem_31 Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem mem_of_submodule_lem_61 {ι : Type} {M : Submodule K (AuxNs536 K n ι)} {c c' : ℝ} {x y : AuxNs536 K n ι}
    (hx : x ∈ M * submoduleDef_45 p _ K 1 c) (hy : y ∈ submoduleDef_45 p _ K 1 c') : x * y ∈ M * submoduleDef_45 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (aux_sym_3570 hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem aux_le_lem_4864 {ι κ : Type} (r : aux_sym_3628 p κ (AuxNs536 K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') :
    aux_sym_8787 p K n b r * submoduleDef_45 p _ K 1 c ≤ aux_sym_8787 p K n k r * submoduleDef_45 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
      aux_sym_3449 h (by exact_mod_cast hb)))
    fun _ h => aux_sym_3449 h hc

def aux_sym_167 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : aux_sym_384 fun _ : ι => n := ⟨(l, j), h⟩

def auxDef_7583 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : AuxNs536 K n ι :=
  (aux_sym_3790 p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def wittRingHomPrimeDef_3 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_37 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittRingHomPrimeDef_3 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem aux_mem_lem_1315 {ι : Type} (hn : 0 < n) (l : ι) : auxDef_7583 p K n l ∈ submoduleDef_45 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (aux_sym_3790 p (fun _ : ι => n) K l).coeff 0 = (X (aux_sym_167 l 0 hn) : AuxNs536 K n ι) := dif_pos hn
  rw [auxDef_7583, hu, X_pow_eq_monomial]
  refine aux_sym_6919.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), aux_sym_377, Finsupp.weight_apply,
      Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [aux_sym_3308, aux_sym_167, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem coeff_lem_47 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((aux_sym_3790 p (fun _ : α => n) K a).coeff j) =
      (aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (aux_sym_3790 p (fun _ : α => n) K a).coeff j = X (aux_sym_167 a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (aux_sym_3790 p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem prod_of_witt_mvpoly_lem {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → AuxNs536 K n (α ⊕ β)) (g : AuxNs536 K n (α ⊕ β))
    (h : ∀ j, auxDef_2247 p K n den num (P j - g * R j)) :
    auxDef_2247 p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
      Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem of_witt_mvpoly_lem_9 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : AuxNs536 K n (α ⊕ β)} (a : ℕ) (h : auxDef_2247 p K n den num (Y - Z)) :
    auxDef_2247 p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem aux_eq_lem_11635 {α β : Type} (u : α) :
    coeffDef_24 p K n (β := β) u = pull p K n Sum.inl (auxDef_7583 p K n u) := by
  rw [auxDef_7583, map_pow, coeff_lem_47]
  rfl

theorem coeff_of_witt_mvpoly_lem_5 {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    aux_sym_5221 p K n (β := β) den =
      pull p K n Sum.inl ((wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, aux_sym_5221]
  congr 1
  have aux_sym_5060 : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : α => n) K)) = wittMvpolyRingHomDef p K fun a =>
          aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [wittMvpolyRingHomDef, comp_eval₂Hom, wittMvpolyRingHomDef]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact coeff_lem_47 a j
  rw [← aux_sym_5060, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem mem_of_witt_mvpoly_lem_11 {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : aux_sym_5221 p K n (β := β) den ∈ submoduleDef_45 p
    (fun _ : α ⊕ β => n) K 1 N := by
  have key : aux_sym_5221 p K n (β := β) den =
      ((wittRingHomPrimeDef_3 p n (AuxNs536 K n (α ⊕ β))).comp
          (wittMvpolyRingHomDef p K fun a => aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, wittMvpolyRingHomDef, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((wittRingHomPrimeDef_3 p n (AuxNs536 K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (AuxNs536 K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (AuxNs536 K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, coeff_eq_of_witt_lem_37, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (aux_sym_3449 (prod_mem_lem_31 _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => aux_mem_lem_1507 (aux_mem_lem_1315 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end AuxNs2723

end aux_sym_5167.V.aux_sym_309

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.V.aux_sym_309.AuxNs3557
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.AuxNs2143

section aux_sym_6286
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def auxDef_4545 (m : ℕ) (l : ι) : aux_sym_384 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem coeff_eq_lem_18 (m : ℕ) (l : ι) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0 = X (auxDef_4545 m l) := by
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem aux_eq_lem_1574 (m : ℕ) (l : ι) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) = X (auxDef_4545 m l) ^ p ^ m := by
  rw [aux_sym_2528, aeval_X, coeff_eq_lem_18, Nat.add_sub_cancel]

theorem aux_eq_lem_5212 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * aux_sym_3308 p (auxDef_4545 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308, auxDef_4545, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem coeff_mem_lem_10 (m : ℕ) {κ : Type} (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => m + 1))
    (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ aux_sym_8787 p K (m + 1) k r := by
  have hd : aux_sym_377 p (1 : κ → ℝ)
      (Finsupp.single (auxDef_4545 m i) (p ^ m)) = 1 := by
    rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]
    exact aux_eq_lem_5212 m 1 i
  have hs : ∀ a ∈ (X (auxDef_4545 m i) ^ p ^ m :
      AuxStruct4 K fun _ : κ => m + 1).support, a = Finsupp.single (auxDef_4545 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (auxDef_4545 m i) ^ p ^ m,
      Submodule.mem_inf.2 ⟨aux_iff_lem_1923.2 fun a ha => ?_, aux_sym_6919.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (auxDef_4545 m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

theorem mvpoly_mem_lem_6 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    aux_sym_2528 p (fun _ : ι => m + 1) K F ∈ submoduleDef_45 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine aux_sym_6919.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := aux_sym_9444.aux_lem_6521
    (f := fun l => auxDef_4545 m l) (e := fun _ => p ^ m)
    (fun l => aux_eq_lem_1574 m l) hb
  have hw : aux_sym_377 p τ (aux_sym_9444.up (fun l => auxDef_4545 m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    aux_sym_9444.finsupp_eq_lem_128 (fun l => aux_eq_lem_5212 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end aux_sym_6286

section frobenius
variable {p : ℕ} [Fact p.Prime]

def wittRingHomDef_5 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_30 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittRingHomDef_5 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem witt_eval_of_mvpoly_lem_4 {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    wittRingHomDef_5 (AuxStruct4 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : ι => m + 1) K (y l)) P) =
      aux_sym_2528 p (fun _ : ι => m + 1) K (rename y (map (wittRingHomDef_5 K m) P)) := by
  have h : (wittRingHomDef_5 (AuxStruct4 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => aux_sym_3790 p (fun _ : ι => m + 1) K (y l)) =
      (aux_sym_2528 p (fun _ : ι => m + 1) K).toRingHom.comp
          ((rename y).toRingHom.comp (map (wittRingHomDef_5 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, coeff_eq_of_witt_lem_30,
          WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, aux_sym_2528, aeval_C,
            MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', coeff_eq_of_witt_lem_30, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, aux_sym_2528, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem of_witt_mvpoly_lem_10 {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    aux_sym_5221 p K (m + 1) (β := β) den = aux_sym_2528 p _ K (rename Sum.inl (map (wittRingHomDef_5 K m) den)) := by
  rw [← witt_eval_of_mvpoly_lem_4 m Sum.inl den, coeff_eq_of_witt_lem_30, aux_sym_5221, wittMvpolyRingHomDef, MvPolynomial.algebraMap_eq,
      Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem aux_lem_9284 {α β : Type} (n : ℕ) (a : α) : coeffDef_24 p K n (β := β) a =
    aux_sym_2528 p _ K (X (.inl a)) := by
  rw [coeffDef_24, aux_sym_2528, aeval_X]

theorem witt_eval_mem_of_mvpoly_lem_2 {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k)
    (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (rename (y q) (map (wittRingHomDef_5 K m) (Rel q))) ∈
      aux_sym_8787 p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : ι => m + 1) K (y q l))
            (Rel q)) := by
  rw [← witt_eval_of_mvpoly_lem_4, coeff_eq_of_witt_lem_30]
  exact coeff_mem_lem_10 m _ k q hk

theorem mvpoly_le_of_ring_hom_lem_4 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem aux_mem_lem_2213 {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) ∈ submoduleDef_45 p _ K τ (τ l) := by
  have h := mvpoly_mem_lem_6 (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem aux_eq_lem_12635 {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem witt_lem_44 {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (aux_sym_3790 p (fun _ : σ => n) K l) =
        aux_sym_3790 p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (aux_sym_3790 p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [aux_sym_3790, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact aux_lem_23598 _ _
  · simp only [aux_sym_3790, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem witt_eval_of_mvpoly_lem {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, aux_eq_lem_12635]
  · funext l
    exact witt_lem_44 n e (y l)
end pull

section aux_sym_10970
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem aux_mem_lem_1730 {M : Submodule K (AuxStruct4 K dep)} {x y : AuxStruct4 K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ submoduleDef_45 p dep K 1 c)
    (hy : y ∈ submoduleDef_45 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
        x ^ E - y ^ E ∈ M * submoduleDef_45 p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine aux_le_lem_9650 ?_ (aux_sym_3570 (aux_mem_lem_1507 hx i) (aux_mem_lem_1507 hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

end aux_sym_10970

end aux_sym_5167.V.aux_sym_309.AuxNs3557

end

end

noncomputable section
namespace aux_sym_5167.V.aux_sym_309
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F aux_sym_4157

theorem aux_le_lem_7866 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ aux_sym_2211 x := by
  have h := aux_lem_19110 F x 1 one_ne_zero
  have h_step_26873 : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : aux_sym_4393 (1 : 𝓞 F) = 0 := by simp [aux_sym_4393]
  rw [h_step_26873, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * aux_sym_2211 x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold aux_sym_2211
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (le_of_place_lem_82 w _))
  rw [← Finset.sum_mul, place_finrank_eq_lem_11] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * aux_sym_2211 x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem norm_eq_lem_63 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    aux_sym_17 (Algebra.norm ℤ x) = aux_sym_4393 x := by
  unfold aux_sym_17 aux_sym_4393
  rw [max_eq_right (NumberFieldFinrankNs4.aux_le_lem_6866 x hx)]

theorem aux_lem_23513 : numberFieldPlaceDef_4 := by
  intro F _ _
  refine ⟨aux_le_lem_1355, fun x y => ?_⟩
  obtain ⟨hmul, aux_sym_1264, hneg, hnn, aux_sym_2075, hnorm, -, hint⟩ := aux_lem_7820 F x y
  refine ⟨hmul, aux_sym_1264, hneg, hnn, aux_sym_2075, aux_le_lem_7866 x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * aux_sym_2211 (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [aux_sym_17] using this
    · rw [norm_eq_lem_63 x hx]
      exact (hnorm hx).2
  · intro hx
    rw [norm_eq_lem_63 x hx, place_log_eq_lem_5 x hx]
  · intro L hL
    refine ⟨fun h w => ?_, le_of_place_exp_lem_7 hL⟩
    have h1 : w (x : F) ≤ Real.exp (aux_sym_2211 x) := by
      unfold aux_sym_2211
      rw [Real.exp_log (by positivity)]
      exact (le_of_place_lem_82 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

end aux_sym_5167.V.aux_sym_309

end
