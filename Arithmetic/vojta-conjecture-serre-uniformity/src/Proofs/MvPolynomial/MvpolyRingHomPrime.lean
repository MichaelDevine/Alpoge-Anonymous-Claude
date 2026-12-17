import Proofs.Submodule.SubmoduleFinsetCoeffEqZero

open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328 AuxNs3239 aux_sym_325)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_87 aux_sym_384 AuxStruct4 aux_sym_10383 aux_sym_5845)

noncomputable section
namespace aux_sym_5167.AuxNs6095.AuxNs4870

section aux_sym_5890
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : AuxStruct160 p dep) (h : ℕ)

abbrev auxDef_4685 : Type := AddMonoidAlgebra Z.N.toAuxStruct26.subalgebraDef_25 (aux_sym_87 dep)

abbrev ringHomDef_92 : Z.N.toAuxStruct26.subalgebraDef_25 →+* auxDef_4685 Z := AddMonoidAlgebra.singleZeroRingHom

theorem aux_eq_lem_3320 (f : Z.N.toAuxStruct26.subalgebraDef_25) :
    ringHomDef_92 Z f = AddMonoidAlgebra.single 0 f := rfl

def auxDef_9973 (β : aux_sym_384 dep) : auxDef_4685 Z := AddMonoidAlgebra.single (Finsupp.single β 1) 1

def sumDef_229 (β : aux_sym_384 dep) : Z.N.toAuxStruct26.subalgebraDef_25 := ∑ s ∈ (Z.r β).support, Z.r β s

def slice (β : aux_sym_384 dep) (v : ℕ) : Z.N.toAuxStruct26.subalgebraDef_25 := Z.G.aux_sym_297 {t | t β = v}

def auxDef_14040 (p h : ℕ) (β : aux_sym_384 dep) : ℕ := p ^ β.1.2 * h

def finsetSumDef_29 (β : aux_sym_384 dep) : auxDef_4685 Z :=
  ∑ v ∈ Finset.range (auxDef_14040 p h β + 1), (auxDef_9973 Z β - ringHomDef_92 Z (sumDef_229 Z β)) ^ v *
    ringHomDef_92 Z (Z.ν β ^ (auxDef_14040 p h β - v) * slice Z β v)

def finsetSumDef_82 (β : aux_sym_384 dep) : auxDef_4685 Z :=
  ∑ v ∈ Finset.range (auxDef_14040 p h β + 1), auxDef_9973 Z β ^ v *
    ringHomDef_92 Z (Z.ν β ^ (auxDef_14040 p h β - v) * slice Z β v)

def aux_sym_381 (F : aux_sym_384 dep → auxDef_4685 Z) : List (aux_sym_384 dep) → auxDef_4685 Z
  | [] => 1
  | β :: l => aux_sym_381 F l * F β

theorem mvpoly_eq_lem_95 (β : aux_sym_384 dep) : Z.ϱ (MvPolynomial.X β) = Z.ν β + sumDef_229 Z β := by
  rw [Z.generator β, sumDef_229, Finsupp.sum]

theorem aux_lt_lem_1190 {β : aux_sym_384 dep} {s : aux_sym_87 dep} (hs : s ∈ (Z.r β).support) {γ : aux_sym_384 dep}
    (hγ : γ ∈ s.support) : β.1.2 < γ.1.2 :=
  ((Z.aux_sym_8281 β s hs).1 γ hγ).2

theorem aux_eq_zero_lem_1945 {β j : aux_sym_384 dep} (hj : j.1.2 ≤ β.1.2) {s : aux_sym_87 dep}
    (hs : s ∈ (Z.r β).support) : s j = 0 :=
  Finsupp.notMem_support_iff.1 fun hjs => absurd hj (not_le.2 (aux_lt_lem_1190 Z hs hjs))

theorem aux_lem_31968 (β : aux_sym_384 dep) (n : ℕ) : AuxNs466 Z.G (Z.ν β ^ n) (Pi.single β n) := by
  have e : n • (Pi.single β 1 : aux_sym_384 dep → ℕ) = Pi.single β n := by
    ext γ; by_cases hγ : γ = β <;> simp [hγ]
  simpa [e] using AuxNs466.pow Z.G (Z.aux_sym_8187 β) n

theorem aux_lem_21932 {j k : aux_sym_384 dep} (hjk : j ≠ k) (n v : ℕ) :
    Commute (Z.ν k ^ n) (slice Z j v) :=
  aux_lem_21246 Z.G (aux_lem_31968 Z k n) fun t => by simp [hjk]

theorem aux_lem_23609 (k : aux_sym_384 dep) {s : aux_sym_87 dep} {j : aux_sym_384 dep} (hsj : s j = 0) (v : ℕ) :
    Commute (Z.r k s) (slice Z j v) :=
  aux_lem_21246 Z.G (Z.fld_1291 k s) fun t => by simp [hsj]

theorem aux_lem_12037 {k j : aux_sym_384 dep} (hj : j.1.2 ≤ k.1.2) (v : ℕ) :
    Commute (sumDef_229 Z k) (slice Z j v) :=
  Commute.sum_left _ _ _ fun _ hs => aux_lem_23609 Z k (aux_eq_zero_lem_1945 Z hj hs) v

theorem aux_lem_7512 (k j : aux_sym_384 dep) (n : ℕ) : Commute (sumDef_229 Z k) (Z.ν j ^ n) :=
  Commute.sum_left _ _ _ fun s _ => ((Z.commute j k 0 s).2.1.symm).pow_right n

theorem aux_lem_3234 (k j : aux_sym_384 dep) : Commute (sumDef_229 Z k) (sumDef_229 Z j) :=
  Commute.sum_left _ _ _ fun s _ => Commute.sum_right _ _ _ fun s' _ => (Z.commute k j s s').2.2

theorem aux_lem_14337 (β : aux_sym_384 dep) (F : auxDef_4685 Z) : Commute (auxDef_9973 Z β) F :=
  AddMonoidAlgebra.single_commute (fun _ => AddCommute.all _ _) (fun _ => Commute.one_left _) F

theorem mvpoly_lem_209 {j k : aux_sym_384 dep} (hjk : j ≠ k) (hj : j.1.2 ≤ k.1.2) :
    Commute (finsetSumDef_29 Z h j) (ringHomDef_92 Z (Z.ϱ (MvPolynomial.X k))) := by
  rw [mvpoly_eq_lem_95]
  refine Commute.sum_left _ _ _ fun v _ => Commute.mul_left ?_ ((Commute.mul_left ?_ ?_).map _)
  · refine Commute.pow_left (Commute.sub_left (aux_lem_14337 Z j _) (Commute.map ?_ _)) v
    exact Commute.add_right (by simpa using aux_lem_7512 Z j k 1) (aux_lem_3234 Z j k)
  · exact Commute.add_right ((Z.commute j k 0 0).1.pow_left _) (aux_lem_7512 Z k j _).symm
  · exact Commute.add_right (by simpa using (aux_lem_21932 Z hjk 1 v).symm)
      (aux_lem_12037 Z hj v).symm

theorem aux_eq_lem_3483 (β : aux_sym_384 dep) (v : ℕ) :
    slice Z β v * Z.ν β = Z.ν β * Z.G.aux_sym_297 {t | t β + 1 = v} := by
  rw [slice, aux_eq_lem_11815 Z.G (Z.aux_sym_8187 β)]
  congr 2
  ext t; simp

theorem mvpoly_eq_lem_146 (β : aux_sym_384 dep) :
    finsetSumDef_29 Z h β * ringHomDef_92 Z (Z.ϱ (MvPolynomial.X β)) = auxDef_9973 Z β * finsetSumDef_29 Z h β -
      (auxDef_9973 Z β - ringHomDef_92 Z (sumDef_229 Z β)) ^ (auxDef_14040 p h β + 1) *
        ringHomDef_92 Z (slice Z β (auxDef_14040 p h β)) := by
  set A := auxDef_9973 Z β - ringHomDef_92 Z (sumDef_229 Z β) with hA
  set T := auxDef_14040 p h β
  have h_step_12352 : Commute (ringHomDef_92 Z (sumDef_229 Z β)) (finsetSumDef_29 Z h β) := by
    refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ((Commute.mul_right ?_ ?_).map _)
    · exact Commute.pow_right (Commute.sub_right (aux_lem_14337 Z β _).symm (Commute.refl _)) v
    · exact aux_lem_7512 Z β β _
    · exact aux_lem_12037 Z le_rfl v
  have h_step_13830 : finsetSumDef_29 Z h β * ringHomDef_92 Z (Z.ν β) =
      A * finsetSumDef_29 Z h β - A ^ (T + 1) * ringHomDef_92 Z (slice Z β T) := by
    simp only [finsetSumDef_29, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : A ^ 0 * ringHomDef_92 Z (Z.ν β ^ (T - 0) * slice Z β 0) * ringHomDef_92 Z (Z.ν β) = 0 := by
      rw [mul_assoc, ← map_mul, mul_assoc, aux_eq_lem_3483]
      simp [aux_sym_6965]
    have hT : A * (A ^ T * ringHomDef_92 Z (Z.ν β ^ (T - T) * slice Z β T)) =
        A ^ (T + 1) * ringHomDef_92 Z (slice Z β T) := by
      rw [Nat.sub_self, pow_zero, one_mul, ← mul_assoc, ← pow_succ']
    rw [h0, add_zero, hT, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun u hu => ?_
    have e : T - (u + 1) + 1 = T - u := by have := Finset.mem_range.1 hu; omega
    calc A ^ (u + 1) * ringHomDef_92 Z (Z.ν β ^ (T - (u + 1)) * slice Z β (u + 1)) *
          ringHomDef_92 Z (Z.ν β)
        = A ^ (u + 1) * ringHomDef_92 Z (Z.ν β ^ (T - (u + 1)) * (slice Z β (u + 1) * Z.ν β)) := by
          rw [mul_assoc, ← map_mul, mul_assoc]
      _ = A ^ (u + 1) * ringHomDef_92 Z (Z.ν β ^ (T - u) * slice Z β u) := by
          rw [aux_eq_lem_3483, ← mul_assoc, ← pow_succ, e, slice]
          simp
      _ = A * (A ^ u * ringHomDef_92 Z (Z.ν β ^ (T - u) * slice Z β u)) := by
          rw [pow_succ', mul_assoc]
  rw [mvpoly_eq_lem_95, map_add, mul_add, h_step_13830, ← h_step_12352.eq, hA]
  noncomm_ring

theorem eq_of_list_lem_88 (F : aux_sym_384 dep → auxDef_4685 Z) (l₁ l₂ : List (aux_sym_384 dep)) :
    aux_sym_381 Z F (l₁ ++ l₂) = aux_sym_381 Z F l₂ * aux_sym_381 Z F l₁ := by
  induction l₁ with
  | nil => simp [aux_sym_381]
  | cons β l ih => simp [aux_sym_381, ih, mul_assoc]

theorem of_list_lem_2 (F : aux_sym_384 dep → auxDef_4685 Z) (x : auxDef_4685 Z) (l : List (aux_sym_384 dep))
    (hl : ∀ j ∈ l, Commute (F j) x) : Commute (aux_sym_381 Z F l) x := by
  induction l with
  | nil => exact Commute.one_left x
  | cons β l ih => exact (ih fun j hj => hl j (by simp [hj])).mul_left (hl β (by simp))

def prodDef_37 (l : List (aux_sym_384 dep)) (x : aux_sym_384 dep → ℕ) : Z.N.toAuxStruct26.subalgebraDef_25 :=
  (l.map fun β => Z.ν β ^ x β).prod

def aux_sym_4545 (l : List (aux_sym_384 dep)) (x : aux_sym_384 dep → ℕ) : aux_sym_87 dep :=
  (l.map fun β => Finsupp.single β (x β)).sum

theorem aux_lem_17601 (β γ : aux_sym_384 dep) (m n : ℕ) : Commute (Z.ν β ^ m) (Z.ν γ ^ n) :=
  ((Z.commute β γ 0 0).1.pow_left m).pow_right n

theorem eq_of_list_lem_87 (l : List (aux_sym_384 dep)) (x y : aux_sym_384 dep → ℕ) :
    prodDef_37 Z l (x + y) = prodDef_37 Z l x * prodDef_37 Z l y := by
  induction l with
  | nil => simp [prodDef_37]
  | cons β l ih =>
    simp only [prodDef_37, List.map_cons, List.prod_cons] at ih ⊢
    have hc : Commute (Z.ν β ^ y β) (l.map fun γ => Z.ν γ ^ x γ).prod :=
      Commute.list_prod_right _ _ fun g hg => by
        obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hg
        exact aux_lem_17601 Z β γ _ _
    rw [ih, Pi.add_apply, pow_add, mul_assoc, ← mul_assoc (Z.ν β ^ y β), hc.eq]
    simp only [mul_assoc]

theorem eq_of_list_lem_78 {l₁ l₂ : List (aux_sym_384 dep)} (hl : l₁.Perm l₂) (x : aux_sym_384 dep → ℕ) :
    prodDef_37 Z l₁ x = prodDef_37 Z l₂ x :=
  (hl.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun β γ =>
    aux_lem_17601 Z β γ _ _))

theorem exists_of_list_lem (l : List (aux_sym_384 dep)) (x : aux_sym_384 dep → ℕ) :
    ∃ δ, AuxNs466 Z.G (prodDef_37 Z l x) δ := by
  induction l with
  | nil => exact ⟨0, fun t => by simp [prodDef_37]⟩
  | cons β l ih =>
    obtain ⟨δ, hδ⟩ := ih
    exact ⟨δ + Pi.single β (x β), show AuxNs466 Z.G (Z.ν β ^ x β * prodDef_37 Z l x) _ from
      (aux_lem_31968 Z β (x β)).mul Z.G hδ⟩

theorem aux_lem_6108 {β γ : aux_sym_384 dep} (h_step_12523 : β ≠ γ) (m : aux_sym_87 dep) (k : ℕ) :
    Commute (AddMonoidAlgebra.single m (Z.ν β ^ k)) (finsetSumDef_82 Z h γ) := by
  refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ?_
  · exact ((aux_lem_14337 Z γ _).symm).pow_right v
  · rw [aux_eq_lem_3320]
    exact AddMonoidAlgebra.single_commute_single (AddCommute.all _ _)
      ((aux_lem_17601 Z β γ _ _).mul_right (aux_lem_21932 Z h_step_12523.symm k v))

theorem finsupp_le_lem_21 (β : aux_sym_384 dep) (u : aux_sym_384 dep → ℕ) :
    finsetSumDef_82 Z h β * ringHomDef_92 Z (Z.G.π u) = if u β ≤ auxDef_14040 p h β then
      AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (auxDef_14040 p h β - u β)) *
        ringHomDef_92 Z (Z.G.π u) else 0 := by
  classical
  have h_step_12338 : ∀ v, auxDef_9973 Z β ^ v * ringHomDef_92 Z (Z.ν β ^ (auxDef_14040 p h β - v) * slice Z β v) *
      ringHomDef_92 Z (Z.G.π u) = if u β = v then AddMonoidAlgebra.single (Finsupp.single β (u β))
        (Z.ν β ^ (auxDef_14040 p h β - u β)) * ringHomDef_92 Z (Z.G.π u) else 0 := by
    intro v
    rw [mul_assoc, ← map_mul, mul_assoc, slice, aux_eq_lem_9406]
    by_cases aux_sym_6589 : u β = v
    · subst aux_sym_6589
      simp only [Set.mem_ofPred_eq, ite_true, auxDef_9973, AddMonoidAlgebra.single_pow, one_pow,
        aux_eq_lem_3320, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      simp
    · simp [aux_sym_6589]
  rw [finsetSumDef_82, Finset.sum_mul]
  simp only [h_step_12338]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem le_of_list_lem_7 (u : aux_sym_384 dep → ℕ) (l : List (aux_sym_384 dep)) (hl : l.Nodup) :
    aux_sym_381 Z (finsetSumDef_82 Z h) l * ringHomDef_92 Z (Z.G.π u) =
      if ∀ β ∈ l, u β ≤ auxDef_14040 p h β then AddMonoidAlgebra.single (aux_sym_4545 l u)
        (prodDef_37 Z l fun β => auxDef_14040 p h β - u β) * ringHomDef_92 Z (Z.G.π u) else 0 := by
  induction l with
  | nil => simp [aux_sym_381, aux_sym_4545, prodDef_37, AddMonoidAlgebra.one_def]
  | cons β l ih =>
    rw [List.nodup_cons] at hl
    rw [aux_sym_381, mul_assoc, finsupp_le_lem_21]
    by_cases hβ : u β ≤ auxDef_14040 p h β
    · rw [ite_eq_left hβ]
      have hc := of_list_lem_2 Z (finsetSumDef_82 Z h)
        (AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (auxDef_14040 p h β - u β))) l
        fun γ hγ => (aux_lem_6108 Z h (β := β) (γ := γ)
          (fun e => hl.1 (e ▸ hγ)) _ _).symm
      rw [← mul_assoc, hc.eq, mul_assoc, ih hl.2]
      by_cases h_step_12352 : ∀ γ ∈ l, u γ ≤ auxDef_14040 p h γ
      · have aux_sym_3246 : ∀ γ ∈ β :: l, u γ ≤ auxDef_14040 p h γ := fun γ hγ => by
          rcases List.mem_cons.1 hγ with rfl | hγ
          exacts [hβ, h_step_12352 γ hγ]
        rw [ite_eq_left h_step_12352, ite_eq_left aux_sym_3246, ← mul_assoc, AddMonoidAlgebra.single_mul_single]
        simp [aux_sym_4545, prodDef_37]
      · rw [ite_eq_right h_step_12352, ite_eq_right fun h' => h_step_12352 fun γ hγ => h' γ (by simp [hγ]),
          mul_zero]
    · rw [ite_eq_right hβ, mul_zero, ite_eq_right fun h' => hβ (h' β (by simp))]

variable [Fintype ι]
def aux_sym_97 (dep : ι → ℕ) : List (aux_sym_384 dep) :=
  (Finset.univ : Finset (aux_sym_384 dep)).toList.mergeSort fun a b => decide (a.1.2 ≤ b.1.2)

def auxDef_2758 : auxDef_4685 Z := aux_sym_381 Z (finsetSumDef_29 Z h) (aux_sym_97 dep)

omit [DecidableEq ι] in
theorem finset_lem_20 : (aux_sym_97 dep).Perm (Finset.univ : Finset (aux_sym_384 dep)).toList :=
  List.mergeSort_perm _ _

omit [DecidableEq ι] in
theorem aux_lem_28460 : (aux_sym_97 dep).Nodup := finset_lem_20.nodup_iff.2 (Finset.nodup_toList _)

omit [DecidableEq ι] in
theorem aux_mem_lem_2140 (β : aux_sym_384 dep) : β ∈ aux_sym_97 dep :=
  finset_lem_20.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ _))

omit [DecidableEq ι] in
theorem aux_le_lem_6872 : (aux_sym_97 dep).Pairwise fun a b => a.1.2 ≤ b.1.2 := by
  have := List.pairwise_mergeSort (le := fun a b : aux_sym_384 dep => decide (a.1.2 ≤ b.1.2))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (Finset.univ : Finset (aux_sym_384 dep)).toList
  unfold aux_sym_97
  simpa using this

theorem finset_eq_lem_23 : (aux_sym_97 dep).toFinset = Finset.univ := by
  ext β; simp [aux_mem_lem_2140]


def aux_sym_7156 (p : ℕ) (β : aux_sym_384 dep) : ι → ℝ := fun l => aux_sym_5845 {l} β.1.1 / (p : ℝ) ^ β.1.2

omit [Fintype ι] in
theorem mem_of_finset_lem_3 {β : aux_sym_384 dep} {S : Finset (aux_sym_384 dep)} (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2)
    {s : aux_sym_87 dep} (hs : s ∈ (Z.r β).support) : ∀ γ ∈ s.support, γ ∉ insert β S := by
  intro γ hγ hmem
  have hlt := aux_lt_lem_1190 Z hs hγ
  rcases Finset.mem_insert.1 hmem with rfl | hmem
  · exact lt_irrefl _ hlt
  · exact absurd (hS γ hmem) (not_le.2 hlt)

section h_step_41859
variable {V : Type} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] (wt : aux_sym_384 dep → V)

theorem of_finset_lem_130 (β : aux_sym_384 dep) (S : Finset (aux_sym_384 dep)) :
    AuxNs618 Z.G wt (finsetSumDef_44 wt S) (finsetSumDef_44 wt S) (auxDef_9973 Z β) (wt β) :=
  finsupp_lem_42 β

theorem of_finset_finsupp_lem_4 {β : aux_sym_384 dep} {S : Finset (aux_sym_384 dep)}
    (hS : ∀ s ∈ (Z.r β).support, ∀ γ ∈ s.support, γ ∉ S) {x : V}
    (hx : ∀ s ∈ (Z.r β).support, x ≤ Finsupp.weight wt s) :
    AuxNs618 Z.G wt (finsetSumDef_44 wt S) (finsetSumDef_44 wt S) (ringHomDef_92 Z (sumDef_229 Z β)) x := by
  rw [sumDef_229, map_sum]
  refine sum_mem_of_finset_lem_64 _ fun s hs => ?_
  rw [aux_eq_lem_3320]
  refine aux_lem_8252 (Z.fld_1291 β s) fun t => ?_
  rw [finsupp_eq_of_finset_lem_3 wt s (hS s hs)]
  gcongr
  exact hx s hs

theorem of_finset_lem_350 {β : aux_sym_384 dep} {S : Finset (aux_sym_384 dep)} (hβ : β ∉ S) (k v : ℕ) :
    AuxNs618 Z.G wt (finsetSumDef_44 wt S) (finsetSumDef_44 wt (insert β S))
      (ringHomDef_92 Z (Z.ν β ^ k * slice Z β v)) (-(v • wt β)) := by
  rw [map_mul]
  have h₁ : AuxNs618 Z.G wt (finsetSumDef_44 wt (insert β S)) (finsetSumDef_44 wt (insert β S))
      (ringHomDef_92 Z (Z.ν β ^ k)) 0 := by
    rw [aux_eq_lem_3320]
    exact aux_lem_8252 (aux_lem_31968 Z β k) fun t => by
      rw [eq_of_finset_lem_316 wt (Finset.mem_insert_self β S), add_zero]
  have h₂ : AuxNs618 Z.G wt (finsetSumDef_44 wt S) (finsetSumDef_44 wt (insert β S))
      (ringHomDef_92 Z (slice Z β v)) (-(v • wt β)) := by
    rw [aux_eq_lem_3320, slice]
    exact aux_lem_9034 fun t ht => by
      rw [eq_of_finset_lem_312 wt hβ, show t β = v from ht, sub_eq_add_neg]
  exact (h₁.mul h₂).mono (le_of_eq (add_zero _).symm)

theorem of_finset_finsupp_lem_3 {β : aux_sym_384 dep}
    (hwt : ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) {S : Finset (aux_sym_384 dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    AuxNs618 Z.G wt (finsetSumDef_44 wt S) (finsetSumDef_44 wt (insert β S)) (finsetSumDef_29 Z h β) 0 := by
  have hA := (of_finset_lem_130 Z wt β (insert β S)).aux_sym_60
    (of_finset_finsupp_lem_4 Z wt (fun s hs => mem_of_finset_lem_3 Z hS hs) hwt)
  refine sum_mem_of_finset_lem_64 _ fun v _ => ((hA.pow v).mul (of_finset_lem_350 Z wt hβ _ v)).mono
    (le_of_eq ?_)
  simp

theorem of_finset_lem_386 (β : aux_sym_384 dep) {S : Finset (aux_sym_384 dep)} (hβ : β ∉ S) :
    AuxNs618 Z.G wt (finsetSumDef_44 wt S) (finsetSumDef_44 wt (insert β S)) (finsetSumDef_82 Z h β) 0 :=
  sum_mem_of_finset_lem_64 _ fun v _ => (((of_finset_lem_130 Z wt β (insert β S)).pow v).mul
    (of_finset_lem_350 Z wt hβ _ v)).mono (le_of_eq (by simp))

theorem of_finset_finsupp_lem_2 {β : aux_sym_384 dep} (hpos : 0 ≤ wt β)
    (hwt : ∀ s ∈ (Z.r β).support, wt β + wt β ≤ Finsupp.weight wt s) {S : Finset (aux_sym_384 dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    AuxNs618 Z.G wt (finsetSumDef_44 wt S) (finsetSumDef_44 wt (insert β S))
      (finsetSumDef_29 Z h β - finsetSumDef_82 Z h β) (wt β) := by
  have hd := fun s hs => mem_of_finset_lem_3 Z hS (β := β) (s := s) hs
  have hB := of_finset_lem_130 Z wt β (insert β S)
  have hA := hB.aux_sym_60 (of_finset_finsupp_lem_4 Z wt hd fun s hs =>
    (le_add_of_nonneg_left hpos).trans (hwt s hs))
  have hAB : AuxNs618 Z.G wt (finsetSumDef_44 wt (insert β S)) (finsetSumDef_44 wt (insert β S))
      (auxDef_9973 Z β - ringHomDef_92 Z (sumDef_229 Z β) - auxDef_9973 Z β) (wt β + wt β) := by
    rw [sub_sub_cancel_left, ← zero_sub]
    exact aux_sym_4339.aux_sym_60 (of_finset_finsupp_lem_4 Z wt hd hwt)
  rw [finsetSumDef_29, finsetSumDef_82, ← Finset.sum_sub_distrib]
  refine sum_mem_of_finset_lem_64 _ fun v _ => ?_
  rw [← sub_mul]
  refine ((hA.aux_lem_295 hB hAB v).mul (of_finset_lem_350 Z wt hβ _ v)).mono (le_of_eq ?_)
  rw [add_smul, one_smul]
  abel

theorem finset_le_of_list_lem (F : aux_sym_384 dep → auxDef_4685 Z)
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      AuxNs618 Z.G wt (finsetSumDef_44 wt S) (finsetSumDef_44 wt (insert β S)) (F β) 0)
    (l : List (aux_sym_384 dep)) : ∀ S : Finset (aux_sym_384 dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      AuxNs618 Z.G wt (finsetSumDef_44 wt S) (finsetSumDef_44 wt (S ∪ l.toFinset)) (aux_sym_381 Z F l) 0 := by
  induction l with
  | nil =>
    intro S _ _ _ _
    simpa [aux_sym_381] using (aux_lem_12747 fun _ => le_rfl :
      AuxNs618 Z.G wt (finsetSumDef_44 wt S) (finsetSumDef_44 wt S) 1 0)
  | cons β l ih =>
    intro S hnd hS h_step_4386 h_step_21305
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at h_step_4386
    have hl := ih (insert β S) hnd.2 (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]) h_step_4386.2
      (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [h_step_4386.1 b hb, h_step_21305 γ hγ b (List.mem_cons_of_mem _ hb)])
    have hβ := hF β S (hS β (by simp)) fun γ hγ => h_step_21305 γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    rw [e] at hl
    simpa [aux_sym_381] using hl.mul hβ

theorem finset_le_of_list_lem_2 (F F₀ : aux_sym_384 dep → auxDef_4685 Z) {w₁ : V}
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      AuxNs618 Z.G wt (finsetSumDef_44 wt S) (finsetSumDef_44 wt (insert β S)) (F β) 0)
    (hF₀ : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      AuxNs618 Z.G wt (finsetSumDef_44 wt S) (finsetSumDef_44 wt (insert β S)) (F₀ β) 0)
    (hD : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      AuxNs618 Z.G wt (finsetSumDef_44 wt S) (finsetSumDef_44 wt (insert β S)) (F β - F₀ β) w₁)
    (l : List (aux_sym_384 dep)) : ∀ S : Finset (aux_sym_384 dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      AuxNs618 Z.G wt (finsetSumDef_44 wt S) (finsetSumDef_44 wt (S ∪ l.toFinset))
        (aux_sym_381 Z F l - aux_sym_381 Z F₀ l) w₁ := by
  induction l with
  | nil => intro S _ _ _ _; simpa [aux_sym_381] using aux_sym_4339
  | cons β l ih =>
    intro S hnd hS h_step_4386 h_step_21305
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at h_step_4386
    have hmem : ∀ γ ∈ l, γ ∉ insert β S := fun γ hγ hmem => by
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]
    have h_step_38568 : ∀ γ ∈ insert β S, ∀ b ∈ l, γ.1.2 ≤ b.1.2 := fun γ hγ b hb => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      exacts [h_step_4386.1 b hb, h_step_21305 γ hγ b (List.mem_cons_of_mem _ hb)]
    have h_step_13205 := hS β (by simp)
    have h_step_26309 : ∀ γ ∈ S, γ.1.2 ≤ β.1.2 := fun γ hγ => h_step_21305 γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    have h₁ := ih (insert β S) hnd.2 hmem h_step_4386.2 h_step_38568
    have h₂ := finset_le_of_list_lem Z wt F₀ hF₀ l (insert β S) hnd.2 hmem h_step_4386.2 h_step_38568
    rw [e] at h₁ h₂
    have split : aux_sym_381 Z F (β :: l) - aux_sym_381 Z F₀ (β :: l) =
        (aux_sym_381 Z F l - aux_sym_381 Z F₀ l) * F β + aux_sym_381 Z F₀ l * (F β - F₀ β) := by
      simp only [aux_sym_381]; noncomm_ring
    rw [split]
    exact ((h₁.mul (hF β S h_step_13205 h_step_26309)).mono (le_of_eq (zero_add _).symm)).add
      ((h₂.mul (hD β S h_step_13205 h_step_26309)).mono (le_of_eq (add_zero _).symm))

theorem finset_of_finsupp_lem
    (hwt : ∀ β, ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) :
    AuxNs618 Z.G wt (finsetSumDef_44 wt ∅) (finsetSumDef_44 wt Finset.univ) (auxDef_2758 Z h) 0 := by
  have := finset_le_of_list_lem Z wt (finsetSumDef_29 Z h)
    (fun β _ hβ hS => of_finset_finsupp_lem_3 Z h wt (hwt β) hβ hS) (aux_sym_97 dep) ∅ aux_lem_28460
    (by simp) aux_le_lem_6872 (by simp)
  rwa [Finset.empty_union, finset_eq_lem_23] at this
end h_step_41859

end aux_sym_5890
end aux_sym_5167.AuxNs6095.AuxNs4870
