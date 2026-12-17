module
public import Proofs.Derivation.DerivationMatrixIdeal
public import Proofs.Matrix.MatrixLinearMapAlgHom4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

def AuxNs2995 (m : ℕ) (F : auxDef_10433 g) : Prop :=
  ∀ x x' : complexDef_120 g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
    x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x'

theorem AuxNs2995.add {m : ℕ} {F G : auxDef_10433 g} (hF : AuxNs2995 m F)
    (hG : AuxNs2995 m G) : AuxNs2995 m (F + G) := fun x x' h => by
  show _ * (F.1 x + G.1 x) = _ * (F.1 x' + G.1 x')
  rw [mul_add, mul_add, hF x x' h, hG x x' h]

theorem AuxNs2995.mul {m n : ℕ} {F G : auxDef_10433 g} (hF : AuxNs2995 m F)
    (hG : AuxNs2995 n G) : AuxNs2995 (m + n) (F * G) := fun x x' h => by
  show _ * (F.1 x * G.1 x) = _ * (F.1 x' * G.1 x')
  linear_combination (x'.1 (.inr none) ^ n * G.1 x) * hF x x' h + (x.1 (.inr none) ^ m * F.1 x') * hG x x' h

theorem aux_lem_10616 (m : ℕ) : AuxNs2995 m (0 : auxDef_10433 g) := fun x x' _ => by
  show _ * 0 = _ * 0
  simp

theorem aux_lem_18443 (F : aux_sym_765 g) : AuxNs2995 0 (algHomComplexDef_21 g F) := by
  intro x x' h
  have e : (⟨fun s => x.1 (.inl s), x.2⟩ : aux_sym_1936 g) = ⟨fun s => x'.1 (.inl s), x'.2⟩ :=
    Subtype.ext (funext fun s => h (.inl s) (by simp))
  show _ * F.1 ⟨fun s => x.1 (.inl s), x.2⟩ = _ * F.1 ⟨fun s => x'.1 (.inl s), x'.2⟩
  rw [e, pow_zero, pow_zero]

theorem aux_lem_18267 (M : ℕ) (c : aux_sym_10374 g M) :
    AuxNs2995 1 (auxDef_6720 (g := g) M c) := by
  intro x x' h
  have e1 : (fun t => x.1 (.inl t)) = fun t => x'.1 (.inl t) := funext fun t => h _ (by simp)
  have e2 : (fun j => x.1 (.inr (some j))) = fun j => x'.1 (.inr (some j)) := funext fun j => h _ (by simp)
  show x'.1 (.inr none) ^ 1 * (x.1 (.inr none) * matrixComplexMultisetDef_6 0 M (matrixDef_67 fun t => x.1 (.inl t))
      ((1 : ℂ) • fun j => x.1 (.inr (some j))) c) = x.1 (.inr none) ^ 1 * (x'.1 (.inr none) *
      matrixComplexMultisetDef_6 0 M (matrixDef_67 fun t => x'.1 (.inl t)) ((1 : ℂ) • fun j => x'.1 (.inr (some j))) c)
  rw [e1, e2]
  ring

theorem card_prod_mem_of_finset_lem_7 {ι : Type} (s : Finset ι) (f : ι → auxDef_10433 g)
    (hf : ∀ i, AuxNs2995 1 (f i)) : AuxNs2995 s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_18443 (g := g) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (hf a).mul ih

abbrev subfieldDef (g : ℕ) : Subfield (auxDef_9557 g) := (localizationRingHomDef_4 g).fieldRange

theorem localization_alg_hom_eq_lem_9 (F : aux_sym_765 g) :
    localizationRingHomDef_4 g (algebraMap (aux_sym_765 g) (FractionRing (aux_sym_765 g)) F) = algHomComplexDef_19 g F :=
  IsFractionRing.lift_algebraMap (g := (algHomComplexDef_19 g).toRingHom) aux_injective_lem_72 F

theorem alg_hom_eq_lem_91 (F : aux_sym_765 g) :
    algebraMap (auxDef_10433 g) (auxDef_9557 g) (algHomComplexDef_21 g F) = algHomComplexDef_19 g F := rfl

theorem aux_mem_lem_1157 (F : aux_sym_765 g) : algHomComplexDef_19 g F ∈ subfieldDef g :=
  ⟨_, localization_alg_hom_eq_lem_9 F⟩

theorem aux_ne_zero_lem_1142 {F : aux_sym_765 g} (hF : F ≠ 0) : algHomComplexDef_19 g F ≠ 0 := fun h =>
  hF (aux_injective_lem_72 (h.trans (map_zero (algHomComplexDef_19 g)).symm))

theorem aux_ne_zero_lem_851 {r : auxDef_9557 g} (hr : r ∈ subfieldDef g) :
    ∃ a b : aux_sym_765 g, b ≠ 0 ∧ r * algHomComplexDef_19 g b = algHomComplexDef_19 g a := by
  obtain ⟨z, rfl⟩ := hr
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := aux_sym_765 g) z
  refine ⟨a, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [map_div₀, localization_alg_hom_eq_lem_9, localization_alg_hom_eq_lem_9,
    div_mul_cancel₀ (algHomComplexDef_19 g a) (aux_ne_zero_lem_1142 (nonZeroDivisors.ne_zero hb))]

def algHomDef_138 (x : auxDef_9557 g) : Prop :=
  ∃ F t : auxDef_10433 g, algHomComplexDef_10 g t ≠ 0 ∧
    x * algebraMap (auxDef_10433 g) (auxDef_9557 g) t = algebraMap (auxDef_10433 g) (auxDef_9557 g) F

def subringDef_3 (g : ℕ) : Subring (auxDef_9557 g) where
  carrier := {x | algHomDef_138 x}
  mul_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * F', t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  add_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * t' + F' * t, t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨F, t, ht, h⟩
    exact ⟨-F, t, ht, by rw [map_neg, ← h]; ring⟩

open Classical in
def auxDef_6290 (x : auxDef_9557 g) : auxDef_9557 g :=
  if h : algHomDef_138 x then
    algHomComplexDef_19 g (algHomComplexDef_10 g h.choose) / algHomComplexDef_19 g (algHomComplexDef_10 g h.choose_spec.choose)
  else 0

theorem of_alg_hom_lem_221 {x : auxDef_9557 g} {F t F' t' : auxDef_10433 g} (ht : algHomComplexDef_10 g t ≠ 0)
    (ht' : algHomComplexDef_10 g t' ≠ 0)
    (h : x * algebraMap (auxDef_10433 g) (auxDef_9557 g) t = algebraMap (auxDef_10433 g) (auxDef_9557 g) F)
    (h' : x * algebraMap (auxDef_10433 g) (auxDef_9557 g) t' = algebraMap (auxDef_10433 g) (auxDef_9557 g) F') :
    algHomComplexDef_19 g (algHomComplexDef_10 g F) / algHomComplexDef_19 g (algHomComplexDef_10 g t) =
      algHomComplexDef_19 g (algHomComplexDef_10 g F') / algHomComplexDef_19 g (algHomComplexDef_10 g t') := by
  rw [div_eq_div_iff (aux_ne_zero_lem_1142 (g := g) ht) (aux_ne_zero_lem_1142 (g := g) ht')]
  have key : F * t' = F' * t := by
    apply IsFractionRing.injective (auxDef_10433 g) (auxDef_9557 g)
    rw [map_mul, map_mul, ← h, ← h']
    ring
  simpa only [map_mul] using congrArg (fun u => algHomComplexDef_19 g (algHomComplexDef_10 g u)) key

theorem eq_of_alg_hom_lem_180 {x : auxDef_9557 g} {F t : auxDef_10433 g} (ht : algHomComplexDef_10 g t ≠ 0)
    (h : x * algebraMap (auxDef_10433 g) (auxDef_9557 g) t = algebraMap (auxDef_10433 g) (auxDef_9557 g) F) :
    auxDef_6290 x = algHomComplexDef_19 g (algHomComplexDef_10 g F) / algHomComplexDef_19 g (algHomComplexDef_10 g t) := by
  have hx : algHomDef_138 x := ⟨F, t, ht, h⟩
  rw [auxDef_6290, dite_eq_left hx]
  exact of_alg_hom_lem_221 hx.choose_spec.choose_spec.1 ht hx.choose_spec.choose_spec.2 h

theorem alg_hom_mem_lem_52 (F : auxDef_10433 g) : algebraMap (auxDef_10433 g) (auxDef_9557 g) F ∈ subringDef_3 g :=
  ⟨F, 1, by rw [map_one]; exact one_ne_zero, by simp⟩

theorem alg_hom_eq_lem_240 (F : auxDef_10433 g) :
    auxDef_6290 (algebraMap (auxDef_10433 g) (auxDef_9557 g) F) = algHomComplexDef_19 g (algHomComplexDef_10 g F) := by
  rw [eq_of_alg_hom_lem_180 (F := F) (t := 1) (by rw [map_one]; exact one_ne_zero) (by rw [map_one, mul_one]), map_one,
    map_one, div_one]

theorem aux_eq_lem_3040 {x x' : auxDef_9557 g} (hx : x ∈ subringDef_3 g) (hx' : x' ∈ subringDef_3 g) :
    auxDef_6290 (x + x') = auxDef_6290 x + auxDef_6290 x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [eq_of_alg_hom_lem_180 ht h, eq_of_alg_hom_lem_180 ht' h', eq_of_alg_hom_lem_180 (F := F * t' + F' * t)
    (by rw [map_mul]; exact mul_ne_zero ht ht') (by rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring)]
  have h1 := aux_ne_zero_lem_1142 ht
  have h2 := aux_ne_zero_lem_1142 ht'
  simp only [map_add, map_mul]
  field_simp

theorem aux_eq_lem_6406 {x x' : auxDef_9557 g} (hx : x ∈ subringDef_3 g) (hx' : x' ∈ subringDef_3 g) :
    auxDef_6290 (x * x') = auxDef_6290 x * auxDef_6290 x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [eq_of_alg_hom_lem_180 ht h, eq_of_alg_hom_lem_180 ht' h', eq_of_alg_hom_lem_180 (F := F * F') (by rw [map_mul]; exact mul_ne_zero ht ht')
    (by rw [map_mul, map_mul, ← h, ← h']; ring), map_mul, map_mul, map_mul, map_mul, mul_div_mul_comm]

theorem sum_eq_of_finset_lem_116 {ι : Type} (s : Finset ι) (f : ι → auxDef_9557 g) (hf : ∀ i ∈ s, f i ∈ subringDef_3 g) :
    auxDef_6290 (∑ i ∈ s, f i) = ∑ i ∈ s, auxDef_6290 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using alg_hom_eq_lem_240 (g := g) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, aux_eq_lem_3040 (hf a (Finset.mem_insert_self a s))
      (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem aux_eq_lem_11752 {r : auxDef_9557 g} (hr : r ∈ subfieldDef g) :
    r ∈ subringDef_3 g ∧ auxDef_6290 r = r := by
  obtain ⟨a, b, hb, hab⟩ := aux_ne_zero_lem_851 hr
  have hb' : algHomComplexDef_10 g (algHomComplexDef_21 g b) ≠ 0 := by rwa [aux_eq_lem_7222]
  refine ⟨⟨algHomComplexDef_21 g a, algHomComplexDef_21 g b, hb', hab⟩, ?_⟩
  rw [eq_of_alg_hom_lem_180 (F := algHomComplexDef_21 g a) hb' hab, aux_eq_lem_7222, aux_eq_lem_7222, ← hab,
    mul_div_cancel_right₀ r (aux_ne_zero_lem_1142 hb)]

theorem aux_mem_lem_2630 (j : Fin g) {x : auxDef_9557 g} (hx : x ∈ subringDef_3 g) :
    derivationComplexDef_9 j x ∈ subringDef_3 g := by
  obtain ⟨F, t, ht, h⟩ := hx
  refine ⟨t * aux_sym_7453 j F - F * aux_sym_7453 j t, t * t, by rw [map_mul]; exact mul_ne_zero ht ht, ?_⟩
  have hd := congrArg (derivationComplexDef_9 j) h
  simp only [Derivation.leibniz, alg_hom_lem_183, smul_eq_mul] at hd
  rw [map_sub, map_mul, map_mul, map_mul, ← h]
  linear_combination (algebraMap (auxDef_10433 g) (auxDef_9557 g) t) * hd

theorem det_mem_of_matrix_subfield_lem {K : Type} [Field K] (S : Subfield K) {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hA _ _) _

def listDef_26 (l : List (Fin g)) (x : auxDef_9557 g) : auxDef_9557 g :=
  l.foldr (fun j h => derivationComplexDef_9 j h) x

theorem eq_of_list_lem_89 (l : List (Fin g)) (j : Fin g) (x : auxDef_9557 g) :
    listDef_26 (l ++ [j]) x = listDef_26 l (derivationComplexDef_9 j x) := by
  simp [listDef_26, List.foldr_append]

theorem eq_of_list_lem_75 (l : List (Fin g)) (x x' : auxDef_9557 g) :
    listDef_26 l (x + x') = listDef_26 l x + listDef_26 l x' := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (derivationComplexDef_9 j) ih).trans (map_add _ _ _)

theorem alg_hom_of_list_lem (l : List (Fin g)) (F : auxDef_10433 g) :
    listDef_26 l (algebraMap (auxDef_10433 g) (auxDef_9557 g) F) =
      algebraMap (auxDef_10433 g) (auxDef_9557 g) (l.foldr (fun j G => aux_sym_7453 j G) F) := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (derivationComplexDef_9 j) ih).trans (alg_hom_lem_183 _ _)

theorem mem_of_list_lem_35 (l : List (Fin g)) {x : auxDef_9557 g} (hx : x ∈ subringDef_3 g) :
    listDef_26 l x ∈ subringDef_3 g := by
  induction l with
  | nil => exact hx
  | cons j l ih => exact aux_mem_lem_2630 j ih

theorem eq_zero_of_list_lem_2 {a h : auxDef_9557 g} (ha : a ∈ subringDef_3 g) (hh : h ∈ subringDef_3 g)
    (aux_sym_5952 : ∀ l, auxDef_6290 (listDef_26 l h) = 0) (l : List (Fin g)) : auxDef_6290 (listDef_26 l (a * h)) = 0 := by
  induction l using List.reverseRecOn generalizing a h with
  | nil => exact (aux_eq_lem_6406 ha hh).trans (by rw [show auxDef_6290 h = 0 from aux_sym_5952 [], mul_zero])
  | append_singleton l j ih =>
    have h_step_53698 := aux_mem_lem_2630 j hh
    have hda := aux_mem_lem_2630 j ha
    rw [eq_of_list_lem_89, Derivation.leibniz, smul_eq_mul, smul_eq_mul, eq_of_list_lem_75,
      aux_eq_lem_3040 (mem_of_list_lem_35 l (mul_mem ha h_step_53698)) (mem_of_list_lem_35 l (mul_mem hh hda)),
      ih ha h_step_53698 (fun l' => by rw [← eq_of_list_lem_89]; exact aux_sym_5952 _), mul_comm h, ih hda hh aux_sym_5952, add_zero]

theorem sum_ne_zero_of_alg_hom_finset_lem {A L ι Λ : Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    (hA : Function.Injective (algebraMap A L)) [DecidableEq ι] (s : Finset ι) (w : ι → Λ → A) (c : ι → L)
    (hc : ∃ i ∈ s, c i ≠ 0) (h : ∀ p, ∑ i ∈ s, c i * algebraMap A L (w i p) = 0) :
    ∃ b : ι → A, (∃ i ∈ s, b i ≠ 0) ∧ ∀ p, ∑ i ∈ s, b i * w i p = 0 := by
  induction s using Finset.induction_on generalizing w c with
  | empty => simp at hc
  | insert j s hj ih =>
    have aux_sym_8036 : ∀ i ∈ s, i ≠ j := fun i hi => ne_of_mem_of_not_mem hi hj
    by_cases hw : ∀ p, w j p = 0
    · refine ⟨Pi.single j 1, ⟨j, Finset.mem_insert_self j s, by simp⟩, fun p => ?_⟩
      rw [Finset.sum_insert hj, hw p, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun i hi => by rw [Pi.single_eq_of_ne (aux_sym_8036 i hi), zero_mul]
    push Not at hw
    obtain ⟨p₀, ha⟩ := hw
    by_cases hcs : ∃ i ∈ s, c i ≠ 0
    · obtain ⟨b', ⟨i₀, hi₀, hb'⟩, hrel⟩ := ih (fun i p => w j p₀ * w i p - w j p * w i p₀) c hcs fun p => by
        have e1 := h p
        have e0 := h p₀
        rw [Finset.sum_insert hj] at e1 e0
        simp only [map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm (c _), ← Finset.mul_sum]
        linear_combination (algebraMap A L (w j p₀)) * e1 - (algebraMap A L (w j p)) * e0
      refine ⟨fun i => if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i,
        ⟨i₀, Finset.mem_insert_of_mem hi₀, by simp only [ite_eq_right (aux_sym_8036 i₀ hi₀)]; exact mul_ne_zero ha hb'⟩, fun p => ?_⟩
      have e := hrel p
      simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (b' _), ← Finset.mul_sum] at e
      have aux_sym_7098 : ∑ i ∈ s, (if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i) * w i p =
          w j p₀ * ∑ i ∈ s, b' i * w i p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (aux_sym_8036 i hi), mul_assoc]
      dsimp only
      rw [Finset.sum_insert hj, ite_eq_left rfl, aux_sym_7098]
      linear_combination e
    · push Not at hcs
      obtain ⟨i, hi, hci⟩ := hc
      obtain rfl : i = j := (Finset.mem_insert.1 hi).resolve_right fun h' => hci (hcs i h')
      have e0 := h p₀
      rw [Finset.sum_insert hj, Finset.sum_eq_zero fun k hk => by rw [hcs k hk, zero_mul], add_zero] at e0
      exact absurd e0 (mul_ne_zero hci fun h0 => ha (hA (h0.trans (map_zero _).symm)))


end aux_sym_5167.aux_sym_6953
