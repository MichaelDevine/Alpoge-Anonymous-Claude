import Proofs.Measure.MeasureMvpolyTrace

open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328 AuxNs3239 aux_sym_325)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_87 aux_sym_384 AuxStruct4 aux_sym_10383 aux_sym_5845)

noncomputable section
namespace aux_sym_5167.AuxNs6095.AuxNs4870

section Grading
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {κ : Type} (G : AuxNs3239 M κ)

theorem aux_sym_6965 : G.aux_sym_297 ∅ = 0 := by simp [AuxNs3239.aux_sym_297]

open Classical in
theorem aux_eq_lem_9406 (s : Set κ) (t : κ) :
    G.aux_sym_297 s * G.π t = if t ∈ s then G.π t else 0 := by
  rw [← G.aux_eq_lem_14439 t, G.aux_eq_lem_1168]
  split_ifs with h
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]
  · rw [Set.inter_singleton_eq_empty.2 h, aux_sym_6965]

open Classical in
theorem aux_eq_lem_4390 (t' t : κ) : G.π t' * G.π t = if t' = t then G.π t else 0 := by
  split_ifs with h
  · rw [h, G.idem]
  · exact G.aux_sym_8686 _ _ h

theorem aux_lem_14623 : ∑ u ∈ G.π.support, G.π u = 1 := G.total

theorem sum_eq_of_finset_lem_155 (s : Finset κ) : G.aux_sym_297 ↑s = ∑ u ∈ s, G.π u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_6965]
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, G.aux_eq_lem_8747 (by simpa using ha), G.aux_eq_lem_14439, ih,
      Finset.sum_insert ha]

theorem aux_lem_20450 (x y : M.toAuxStruct26.subalgebraDef_25) (t t'' : κ) : G.π t'' * (x * y) * G.π t =
    ∑ u ∈ G.π.support, G.π t'' * x * G.π u * (G.π u * y * G.π t) := by
  calc G.π t'' * (x * y) * G.π t = G.π t'' * (x * (∑ u ∈ G.π.support, G.π u) * y) * G.π t := by
        rw [aux_lem_14623, mul_one]
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        calc G.π t'' * (x * G.π u * y) * G.π t = G.π t'' * x * (G.π u * G.π u) * y * G.π t := by
              rw [G.idem]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]

theorem aux_eq_zero_lem_1199 {x : M.toAuxStruct26.subalgebraDef_25} {t : κ} (h : ∀ t', G.π t' * x * G.π t = 0) :
    x * G.π t = 0 := by
  calc x * G.π t = (∑ u ∈ G.π.support, G.π u) * x * G.π t := by rw [aux_lem_14623, one_mul]
    _ = 0 := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_eq_zero fun u _ => h u

theorem aux_eq_zero_lem_132 {x : M.toAuxStruct26.subalgebraDef_25} (h : ∀ t t', G.π t' * x * G.π t = 0) :
    x = 0 := by
  calc x = x * ∑ u ∈ G.π.support, G.π u := by rw [aux_lem_14623, mul_one]
    _ = 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun u _ => aux_eq_zero_lem_1199 G (h u)

theorem aux_iff_lem_1415 {s : Set κ} {x : Unit → M.toAuxStruct26.W} :
    x ∈ (G.aux_sym_60 s).1 ↔ ∀ i, (G.aux_sym_297 s).1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  have e := congrArg (fun f : M.toAuxStruct26.subalgebraDef_25 => f.1 (y i)) (G.aux_eq_lem_1168 s s)
  simpa [Set.inter_self] using e

def AuxNs466 [Add κ] (f : M.toAuxStruct26.subalgebraDef_25) (δ : κ) : Prop := ∀ t, f * G.π t = G.π (t + δ) * f

theorem aux_eq_lem_11815 [Add κ] {f : M.toAuxStruct26.subalgebraDef_25} {δ : κ} (hf : AuxNs466 G f δ)
    (s : Set κ) : G.aux_sym_297 s * f = f * G.aux_sym_297 {t | t + δ ∈ s} := by
  classical
  calc G.aux_sym_297 s * f = ∑ u ∈ G.π.support, G.aux_sym_297 s * (f * G.π u) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, aux_lem_14623, mul_one]
    _ = ∑ u ∈ G.π.support, f * (if u + δ ∈ s then G.π u else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hf u, ← mul_assoc, aux_eq_lem_9406]
        split_ifs
        · exact (hf u).symm
        · simp
    _ = f * G.aux_sym_297 {t | t + δ ∈ s} := by
        rw [← Finset.mul_sum]; simp [AuxNs3239.aux_sym_297, Finsupp.sum]

theorem aux_lem_21246 [Add κ] {f : M.toAuxStruct26.subalgebraDef_25} {δ : κ} (hf : AuxNs466 G f δ)
    {s : Set κ} (hs : ∀ t, t + δ ∈ s ↔ t ∈ s) : Commute f (G.aux_sym_297 s) := by
  rw [Commute, SemiconjBy, aux_eq_lem_11815 G hf, show {t | t + δ ∈ s} = s from Set.ext hs]

theorem AuxNs466.mul [AddSemigroup κ] {f g : M.toAuxStruct26.subalgebraDef_25} {δ δ' : κ} (hf : AuxNs466 G f δ)
    (hg : AuxNs466 G g δ') : AuxNs466 G (f * g) (δ' + δ) := fun t => by
  rw [mul_assoc, hg t, ← mul_assoc, hf, mul_assoc, add_assoc]

theorem AuxNs466.pow [AddMonoid κ] {f : M.toAuxStruct26.subalgebraDef_25} {δ : κ} (hf : AuxNs466 G f δ) (n : ℕ) :
    AuxNs466 G (f ^ n) (n • δ) := by
  induction n with
  | zero => intro t; simp
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul G hf

theorem aux_iff_lem_291 {x : Unit → M.toAuxStruct26.W} : x ∈ (⊥ : M.Sub Unit).1 ↔ x = 0 := by
  rw [Sub.aux_eq_lem_65, Submodule.mem_bot]

theorem aux_eq_lem_4517 (f g : M.toAuxStruct26.subalgebraDef_25) (w : M.toAuxStruct26.W) : (f * g).1 w = f.1 (g.1 w) := rfl
end Grading

section AuxNs618
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι : Type} {dep : ι → ℕ} (G : AuxNs3239 M (aux_sym_384 dep → ℕ))
  {V : Type} [AddCommGroup V] [PartialOrder V] (wt : aux_sym_384 dep → V)

def AuxNs618 (c c' : (aux_sym_384 dep → ℕ) → V) (F : AddMonoidAlgebra M.toAuxStruct26.subalgebraDef_25 (aux_sym_87 dep))
    (w : V) : Prop :=
  ∀ a t t', G.π t' * F.coeff a * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt a + c' t'

variable {G wt} {c c' c'' : (aux_sym_384 dep → ℕ) → V} {F F' : AddMonoidAlgebra M.toAuxStruct26.subalgebraDef_25 (aux_sym_87 dep)}
  {w w' : V}

theorem AuxNs618.mono [IsOrderedAddMonoid V] (h : AuxNs618 G wt c c' F w) (hw : w' ≤ w) :
    AuxNs618 G wt c c' F w' :=
  fun a t t' aux_sym_8036 => (add_le_add_right hw _).trans (h a t t' aux_sym_8036)

theorem aux_sym_4339 : AuxNs618 G wt c c' 0 w := fun a t t' aux_sym_8036 => by simp at aux_sym_8036

theorem AuxNs618.add (h : AuxNs618 G wt c c' F w) (h' : AuxNs618 G wt c c' F' w) :
    AuxNs618 G wt c c' (F + F') w := by
  intro a t t' aux_sym_8036
  by_contra hlt
  apply aux_sym_8036
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, add_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), add_zero]

theorem AuxNs618.aux_sym_60 (h : AuxNs618 G wt c c' F w) (h' : AuxNs618 G wt c c' F' w) :
    AuxNs618 G wt c c' (F - F') w := by
  intro a t t' aux_sym_8036
  by_contra hlt
  apply aux_sym_8036
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub, sub_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), sub_zero]

theorem sum_mem_of_finset_lem_64 {κ : Type} (s : Finset κ)
    {F : κ → AddMonoidAlgebra M.toAuxStruct26.subalgebraDef_25 (aux_sym_87 dep)} (h : ∀ k ∈ s, AuxNs618 G wt c c' (F k) w) :
    AuxNs618 G wt c c' (∑ k ∈ s, F k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aux_sym_4339 : AuxNs618 G wt c c' 0 w)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem of_finsupp_lem_6 {m : aux_sym_87 dep} {f : M.toAuxStruct26.subalgebraDef_25}
    (h : ∀ t t', G.π t' * f * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt m + c' t') :
    AuxNs618 G wt c c' (AddMonoidAlgebra.single m f) w := by
  classical
  intro a t t' aux_sym_8036
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at aux_sym_8036
  split_ifs at aux_sym_8036 with ha
  · subst ha; exact h t t' aux_sym_8036
  · simp at aux_sym_8036

theorem AuxNs618.mul [IsOrderedAddMonoid V] (h' : AuxNs618 G wt c' c'' F' w')
    (h : AuxNs618 G wt c c' F w) : AuxNs618 G wt c c'' (F' * F) (w + w') := by
  classical
  intro a t t'' aux_sym_8036
  by_contra hlt
  apply aux_sym_8036
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
  split_ifs with ha
  · rw [aux_lem_20450]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra hu
    have h₁ := h' a₁ u t'' (left_ne_zero_of_mul hu)
    have h₂ := h a₂ t u (right_ne_zero_of_mul hu)
    apply hlt
    rw [← ha, map_add]
    calc c t + (w + w') = c t + w + w' := (add_assoc _ _ _).symm
      _ ≤ Finsupp.weight wt a₂ + c' u + w' := by gcongr
      _ = Finsupp.weight wt a₂ + (c' u + w') := add_assoc _ _ _
      _ ≤ Finsupp.weight wt a₂ + (Finsupp.weight wt a₁ + c'' t'') := by gcongr
      _ = Finsupp.weight wt a₁ + Finsupp.weight wt a₂ + c'' t'' := by abel
  · simp

theorem aux_lem_12747 (hc : ∀ t, c t ≤ c' t) : AuxNs618 G wt c c' 1 0 := by
  rw [AddMonoidAlgebra.one_def]
  refine of_finsupp_lem_6 fun t t' aux_sym_8036 => ?_
  rw [mul_one, aux_eq_lem_4390] at aux_sym_8036
  split_ifs at aux_sym_8036 with ht
  · subst ht; simpa using hc t'
  · exact absurd rfl aux_sym_8036

theorem AuxNs618.pow [IsOrderedAddMonoid V] (h : AuxNs618 G wt c c F w) (n : ℕ) :
    AuxNs618 G wt c c (F ^ n) (n • w) := by
  induction n with
  | zero => simpa using (aux_lem_12747 fun _ => le_rfl : AuxNs618 G wt c c 1 0)
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul h

theorem AuxNs618.aux_lem_295 [IsOrderedAddMonoid V]
    {A B : AddMonoidAlgebra M.toAuxStruct26.subalgebraDef_25 (aux_sym_87 dep)} {x : V} (hA : AuxNs618 G wt c c A x)
    (hB : AuxNs618 G wt c c B x) (hAB : AuxNs618 G wt c c (A - B) (x + x)) (v : ℕ) :
    AuxNs618 G wt c c (A ^ v - B ^ v) ((v + 1) • x) := by
  induction v with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact aux_sym_4339
  | succ v ih =>
    have e : A ^ (v + 1) - B ^ (v + 1) = A * (A ^ v - B ^ v) + (A - B) * B ^ v := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    refine ((hA.mul ih).mono (le_of_eq ?_)).add (((hAB.mul (hB.pow v))).mono (le_of_eq ?_))
    · rw [succ_nsmul _ (v + 1)]
    · simp only [add_smul, one_smul, add_assoc]

theorem aux_lem_8252 {f : M.toAuxStruct26.subalgebraDef_25} {δ : aux_sym_384 dep → ℕ} (hf : AuxNs466 G f δ)
    (h : ∀ t, c t + w ≤ c' (t + δ)) : AuxNs618 G wt c c' (AddMonoidAlgebra.single 0 f) w := by
  refine of_finsupp_lem_6 fun t t' aux_sym_8036 => ?_
  rw [mul_assoc, hf t, ← mul_assoc, aux_eq_lem_4390] at aux_sym_8036
  split_ifs at aux_sym_8036 with ht
  · subst ht; simpa using h t
  · simp at aux_sym_8036

theorem aux_lem_9034 {s : Set (aux_sym_384 dep → ℕ)} (h : ∀ t ∈ s, c t + w ≤ c' t) :
    AuxNs618 G wt c c' (AddMonoidAlgebra.single 0 (G.aux_sym_297 s)) w := by
  refine of_finsupp_lem_6 fun t t' aux_sym_8036 => ?_
  rw [mul_assoc, aux_eq_lem_9406] at aux_sym_8036
  split_ifs at aux_sym_8036 with hs
  · rw [aux_eq_lem_4390] at aux_sym_8036
    split_ifs at aux_sym_8036 with ht
    · subst ht; simpa using h _ hs
    · simp at aux_sym_8036
  · simp at aux_sym_8036

theorem finsupp_lem_42 [IsOrderedAddMonoid V] (β : aux_sym_384 dep) :
    AuxNs618 G wt c c (AddMonoidAlgebra.single (Finsupp.single β 1) 1) (wt β) := by
  refine of_finsupp_lem_6 fun t t' aux_sym_8036 => ?_
  rw [mul_one, aux_eq_lem_4390] at aux_sym_8036
  split_ifs at aux_sym_8036 with ht
  · subst ht
    rw [Finsupp.weight_single, one_smul, add_comm]
  · simp at aux_sym_8036

theorem of_finsupp_lem_5 [IsOrderedAddMonoid V] (hw : ∀ a : aux_sym_87 dep, 0 ≤ Finsupp.weight wt a)
    (hc : ∀ t, 0 ≤ c' t) (F : AddMonoidAlgebra M.toAuxStruct26.subalgebraDef_25 (aux_sym_87 dep)) :
    AuxNs618 G wt (fun _ => 0) c' F 0 :=
  fun a _ t' _ => by simpa using add_nonneg (hw a) (hc t')
end AuxNs618

section Weight
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {V : Type} [AddCommGroup V] (wt : aux_sym_384 dep → V)

def finsetSumDef_44 (S : Finset (aux_sym_384 dep)) (t : aux_sym_384 dep → ℕ) : V := ∑ β ∈ Sᶜ, t β • wt β

theorem finset_eq_zero_lem_13 (t : aux_sym_384 dep → ℕ) : finsetSumDef_44 wt Finset.univ t = 0 := by
  simp [finsetSumDef_44]

theorem eq_of_finset_lem_316 {S : Finset (aux_sym_384 dep)} {β : aux_sym_384 dep} (hβ : β ∈ S) (n : ℕ)
    (t : aux_sym_384 dep → ℕ) : finsetSumDef_44 wt S (t + Pi.single β n) = finsetSumDef_44 wt S t := by
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have : γ ≠ β := fun e => (Finset.mem_compl.1 hγ) (e ▸ hβ)
  simp [this]

theorem eq_of_finset_lem_312 {S : Finset (aux_sym_384 dep)} {β : aux_sym_384 dep} (hβ : β ∉ S)
    (t : aux_sym_384 dep → ℕ) : finsetSumDef_44 wt (insert β S) t = finsetSumDef_44 wt S t - t β • wt β := by
  rw [finsetSumDef_44, finsetSumDef_44, Finset.compl_insert, Finset.sum_erase_eq_sub (Finset.mem_compl.2 hβ)]

theorem finsupp_eq_of_finset_lem_3 {S : Finset (aux_sym_384 dep)} (s : aux_sym_87 dep)
    (hs : ∀ γ ∈ s.support, γ ∉ S) (t : aux_sym_384 dep → ℕ) :
    finsetSumDef_44 wt S (t + s) = finsetSumDef_44 wt S t + Finsupp.weight wt s := by
  rw [Finsupp.weight_eq_sum, finsetSumDef_44, finsetSumDef_44]
  rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) fun γ _ hγ => ?_]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by simp [add_smul]
  · have : γ ∉ s.support := fun h => hs γ h (by simpa using hγ)
    simp [Finsupp.notMem_support_iff.1 this]
end Weight

end aux_sym_5167.AuxNs6095.AuxNs4870
