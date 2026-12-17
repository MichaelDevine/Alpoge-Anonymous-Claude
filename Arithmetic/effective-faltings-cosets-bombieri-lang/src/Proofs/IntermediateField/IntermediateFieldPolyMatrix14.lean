module
public import Proofs.IntermediateField.IntermediateFieldKaehlerPoly6
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial IntermediateField

namespace AuxNs5365

section auxDef_10291
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def AuxNs422 (t r : K) : Prop := ∃ p : k[X], r = aeval t p

def AuxNs314 (t r : K) : Prop :=
  ∃ a b : k[X], b ≠ 0 ∧ a.natDegree ≤ b.natDegree ∧ r = aeval t a / aeval t b

variable {k}

theorem sum_mem_of_finset_lem_72 {ι : Type} (P : K → Prop) (h0 : P 0) (aux_sym_1264 : ∀ x y, P x → P y → P (x + y))
    (s : Finset ι) (f : ι → K) (hf : ∀ i, P (f i)) : P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact aux_sym_1264 _ _ (hf a) ih

theorem aeval_mem_lem_8 (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ := by
  rw [← AdjoinSimple.coe_aeval_gen_apply]; exact SetLike.coe_mem _

theorem aux_mem_lem_1607 (t : K) (z : ℤ) : t ^ z ∈ k⟮t⟯ := by
  have := (AdjoinSimple.gen k t ^ z).2
  rwa [← IntermediateField.algebraMap_apply, map_zpow₀, IntermediateField.algebraMap_apply,
    AdjoinSimple.coe_gen] at this

theorem aeval_ne_zero_lem_27 {t : K} (ht : Transcendental k t) {b : k[X]} (hb : b ≠ 0) : aeval t b ≠ 0 :=
  fun h => hb (transcendental_iff.mp ht b h)

theorem aux_ne_zero_lem_1125 {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  simpa using aeval_ne_zero_lem_27 ht (X_ne_zero (R := k))

theorem aux_lem_24769 {t : K} (ht : Transcendental k t) {f g : k[X]} (h : aeval t f = aeval t g) : f = g :=
  sub_eq_zero.mp (transcendental_iff.mp ht _ (by rw [map_sub, h, sub_self]))

theorem AuxNs422.aux_sym_208 {t r : K} (h : AuxNs422 k t r) : r ∈ k⟮t⟯ := by
  obtain ⟨p, rfl⟩ := h; exact aeval_mem_lem_8 t p

theorem AuxNs314.aux_sym_208 {t r : K} (h : AuxNs314 k t r) : r ∈ k⟮t⟯ := by
  obtain ⟨a, b, -, -, rfl⟩ := h; exact div_mem (aeval_mem_lem_8 t a) (aeval_mem_lem_8 t b)

theorem AuxNs422.aux_sym_256 (t : K) : AuxNs422 k t 0 := ⟨0, by simp⟩

theorem AuxNs422.add {t x y : K} (hx : AuxNs422 k t x) (hy : AuxNs422 k t y) : AuxNs422 k t (x + y) := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, by rw [map_add]⟩

theorem AuxNs422.mul {t x y : K} (hx : AuxNs422 k t x) (hy : AuxNs422 k t y) : AuxNs422 k t (x * y) := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, by rw [map_mul]⟩

theorem AuxNs314.aux_sym_256 (t : K) : AuxNs314 k t 0 := ⟨0, 1, one_ne_zero, by simp, by simp⟩

theorem AuxNs314.add {t : K} (ht : Transcendental k t) {x y : K} (hx : AuxNs314 k t x)
    (hy : AuxNs314 k t y) : AuxNs314 k t (x + y) := by
  obtain ⟨a, b, hb, hab, rfl⟩ := hx
  obtain ⟨a', b', hb', hab', rfl⟩ := hy
  refine ⟨a * b' + a' * b, b * b', mul_ne_zero hb hb', ?_, ?_⟩
  · rw [natDegree_mul hb hb']
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by omega)
  · rw [div_add_div _ _ (aeval_ne_zero_lem_27 ht hb) (aeval_ne_zero_lem_27 ht hb')]
    simp only [map_add, map_mul]; ring

theorem AuxNs314.mul {t x y : K} (hx : AuxNs314 k t x) (hy : AuxNs314 k t y) : AuxNs314 k t (x * y) := by
  obtain ⟨a, b, hb, hab, rfl⟩ := hx
  obtain ⟨a', b', hb', hab', rfl⟩ := hy
  refine ⟨a * a', b * b', mul_ne_zero hb hb', ?_, by rw [map_mul, map_mul, div_mul_div_comm]⟩
  rw [natDegree_mul hb hb']; exact natDegree_mul_le.trans (by omega)

theorem aeval_of_poly_lem_11 (t : K) {p : k[X]} {e : ℤ} (h : (p.natDegree : ℤ) ≤ e) :
    AuxNs314 k t (aeval t p * t ^ (-e)) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ e)
  refine ⟨p, X ^ n, pow_ne_zero _ X_ne_zero, by rw [natDegree_X_pow]; omega, ?_⟩
  rw [zpow_neg, zpow_natCast, map_pow, aeval_X, div_eq_mul_inv]

theorem aux_lem_28105 (t : K) {e : ℤ} (h : e ≤ 0) : AuxNs314 k t (t ^ e) := by
  simpa using aeval_of_poly_lem_11 (k := k) t (p := 1) (e := -e)
    (by simp only [natDegree_one, Nat.cast_zero]; omega)

theorem poly_le_of_aeval_lem_6 {t : K} (ht : Transcendental k t) {p : k[X]} (hp : p ≠ 0) {e : ℤ}
    (h : AuxNs314 k t (aeval t p * t ^ (-e))) : (p.natDegree : ℤ) ≤ e := by
  obtain ⟨a, b, hb, hab, he⟩ := h
  have hb' := aeval_ne_zero_lem_27 ht hb
  have aux_sym_9449 := aux_ne_zero_lem_1125 ht
  have key : ∀ n₁ n₂ : ℕ, p * X ^ n₂ * b = a * X ^ n₁ → (p.natDegree : ℤ) ≤ n₁ - n₂ := by
    intro n₁ n₂ hpa
    have h1 := congrArg natDegree hpa
    rw [natDegree_mul (mul_ne_zero hp (pow_ne_zero _ X_ne_zero)) hb,
      natDegree_mul hp (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at h1
    have h2 : (a * X ^ n₁).natDegree ≤ a.natDegree + n₁ :=
      natDegree_mul_le.trans (by rw [natDegree_X_pow])
    omega
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · have := key n 0 (aux_lem_24769 ht ?_)
    · simpa using this
    rw [zpow_neg, zpow_natCast] at he
    simp only [map_mul, map_pow, aeval_X, pow_zero, mul_one]
    field_simp at he
    linear_combination he
  · have := key 0 n (aux_lem_24769 ht ?_)
    · simpa using this
    rw [neg_neg, zpow_natCast] at he
    simp only [map_mul, map_pow, aeval_X, pow_zero, mul_one]
    field_simp at he
    linear_combination he

end auxDef_10291

section Basis
variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι] [DecidableEq ι] {t : K}

theorem aux_mem_lem_2522 {x y : K} (hx : x ∈ auxDef_12189 k K t) (hy : y ∈ auxDef_12189 k K t) : x * y ∈ auxDef_12189 k K t :=
  fun O hO ht => mul_mem (hx O hO ht) (hy O hO ht)

theorem aux_mem_lem_2502 {x y : K} (hx : x ∈ auxDef_11221 k K t) (hy : y ∈ auxDef_11221 k K t) : x * y ∈ auxDef_11221 k K t :=
  fun O hO ht => mul_mem (hx O hO ht) (hy O hO ht)

theorem aux_mem_lem_303 : (1 : K) ∈ auxDef_12189 k K t := fun O _ _ => one_mem O

theorem aux_mem_lem_2550 : (1 : K) ∈ auxDef_11221 k K t := fun O _ _ => one_mem O

theorem aux_mem_lem_1051 : t ∈ auxDef_12189 k K t := fun _ _ ht => ht

theorem alg_hom_mem_lem_34 (hC : AuxNs6158) (hK : IntermediateFieldAlgHomStruct k K) {x : K} (hf : x ∈ auxDef_12189 k K t)
    (hi : x ∈ auxDef_11221 k K t) : x ∈ Set.range (algebraMap k K) :=
  hC k K hK x fun O hO => by
    by_cases ht : t ∈ O
    exacts [hf O hO ht, hi O hO ht]

omit [DecidableEq ι] in
theorem poly_aeval_iff_lem_6 (v : ι → K) (x : K) :
    (∃ p : ι → k[X], x = ∑ l, aeval t (p l) * v l) ↔
      ∃ r : ι → K, (∀ l, AuxNs422 k t (r l)) ∧ x = ∑ l, r l * v l := by
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨fun l => aeval t (p l), fun l => ⟨p l, rfl⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    choose p hp using hr
    exact ⟨p, Finset.sum_congr rfl fun l _ => by rw [hp l]⟩

omit [DecidableEq ι] in
theorem poly_aeval_iff_lem_3 (v : ι → K) (x : K) :
    (∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
      x = ∑ l, aeval t (a l) / aeval t (b l) * v l) ↔
    ∃ r : ι → K, (∀ l, AuxNs314 k t (r l)) ∧ x = ∑ l, r l * v l := by
  constructor
  · rintro ⟨a, b, hb, hab, rfl⟩; exact ⟨_, fun l => ⟨a l, b l, hb l, hab l, rfl⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    choose a b hb hab hr using hr
    exact ⟨a, b, hb, hab, Finset.sum_congr rfl fun l _ => by rw [hr l]⟩

theorem transfer (P : K → Prop) (h0 : P 0) (aux_sym_1264 : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ x y, P x → P y → P (x * y)) {v v' w : ι → K} (l₀ : ι) (hw : ∀ l, P (w l))
    (aux_sym_6589 : ∀ l, v l = v' l + w l * v' l₀) {x : K} (hx : ∃ r : ι → K, (∀ l, P (r l)) ∧ x = ∑ l, r l * v l) :
    ∃ r : ι → K, (∀ l, P (r l)) ∧ x = ∑ l, r l * v' l := by
  obtain ⟨r, hr, rfl⟩ := hx
  refine ⟨fun l => r l + if l = l₀ then ∑ j, r j * w j else 0, fun l => aux_sym_1264 _ _ (hr l) ?_, ?_⟩
  · split_ifs
    exacts [sum_mem_of_finset_lem_72 P h0 aux_sym_1264 _ _ fun j => hmul _ _ (hr j) (hw j), h0]
  · simp only [aux_sym_6589, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_assoc]

omit [DecidableEq ι] in
theorem aux_eq_zero_lem_20 {ω : ι → K} (hω : LinearIndependent k⟮t⟯ ω) (g : ι → K) (hg : ∀ l, g l ∈ k⟮t⟯)
    (h : ∑ l, g l * ω l = 0) (l : ι) : g l = 0 := by
  have := Fintype.linearIndependent_iff.mp hω (fun l => ⟨g l, hg l⟩) (by simpa [smul_def] using h) l
  simpa using congrArg (fun x : k⟮t⟯ => (x : K)) this

theorem trace_of_sum_lem (P : K → Prop) (h0 : P 0) (aux_sym_1264 : ∀ x y, P x → P y → P (x + y))
    (hmem : ∀ r, P r → r ∈ k⟮t⟯) (b : Module.Basis ι k⟮t⟯ K) {e : ι → K} (he : ∀ i, e i ≠ 0)
    (hem : ∀ i, e i ∈ k⟮t⟯) {x : K}
    (hx : ∀ i, ∃ r : ι → K, (∀ j, P (r j)) ∧ x * (b i * e i) = ∑ j, r j * (b j * e j)) :
    P (Algebra.trace k⟮t⟯ K x) := by
  rw [Algebra.trace_eq_matrix_trace b x, Matrix.trace, coe_sum]
  refine sum_mem_of_finset_lem_72 P h0 aux_sym_1264 _ _ fun i => ?_
  obtain ⟨r, hr, hxr⟩ := hx i
  have aux_sym_5070 := he i
  let g : ι → k⟮t⟯ := fun j => ⟨r j * e j / e i, div_mem (mul_mem (hmem _ (hr j)) (hem j)) (hem i)⟩
  have hsum : x * b i = b.equivFun.symm g := by
    rw [Module.Basis.equivFun_symm_apply]
    apply mul_right_cancel₀ aux_sym_5070
    rw [mul_assoc, hxr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_def, smul_eq_mul]
    simp only [g]
    field_simp
  have h_step_24246 : b.repr (x * b i) i = g i := by
    rw [← Module.Basis.equivFun_apply, hsum, LinearEquiv.apply_symm_apply]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, h_step_24246, g]
  rw [mul_div_cancel_right₀ _ aux_sym_5070]; exact hr i

variable {ω : ι → K} {d : ι → ℤ}

omit [DecidableEq ι] in
theorem sum_iff_lem_14 (hω : AuxStruct253 k K t ω d) (x : K) :
    x ∈ auxDef_12189 k K t ↔ ∃ r : ι → K, (∀ l, AuxNs422 k t (r l)) ∧ x = ∑ l, r l * ω l := by
  rw [hω.fin, poly_aeval_iff_lem_6]

omit [DecidableEq ι] in
theorem aux_iff_lem_1944 (hω : AuxStruct253 k K t ω d) (x : K) :
    x ∈ auxDef_11221 k K t ↔ ∃ r : ι → K, (∀ l, AuxNs314 k t (r l)) ∧ x = ∑ l, r l * (ω l * t ^ (-d l)) := by
  rw [hω.inf, poly_aeval_iff_lem_3]

theorem aux_mem_lem_580 (hω : AuxStruct253 k K t ω d) (l : ι) : ω l ∈ auxDef_12189 k K t :=
  (sum_iff_lem_14 hω _).2 ⟨fun j => if j = l then 1 else 0,
    fun j => by dsimp only; split_ifs; exacts [⟨1, by simp⟩, ⟨0, by simp⟩], by simp [ite_mul]⟩

theorem aux_mem_lem_1200 (hω : AuxStruct253 k K t ω d) (l : ι) : ω l * t ^ (-d l) ∈ auxDef_11221 k K t :=
  (aux_iff_lem_1944 hω _).2 ⟨fun j => if j = l then 1 else 0,
    fun j => by dsimp only; split_ifs; exacts [⟨1, 1, one_ne_zero, le_rfl, by simp⟩, AuxNs314.aux_sym_256 t], by simp [ite_mul]⟩

theorem aux_mem_lem_1988 (hω : AuxStruct253 k K t ω d) {r : K} (hr : AuxNs314 k t r) :
    r ∈ auxDef_11221 k K t := by
  obtain ⟨s, hs, h1⟩ := (aux_iff_lem_1944 hω 1).1 aux_mem_lem_2550
  refine (aux_iff_lem_1944 hω r).2 ⟨fun l => r * s l, fun l => hr.mul (hs l), ?_⟩
  calc r = r * 1 := (mul_one r).symm
    _ = _ := by rw [h1, Finset.mul_sum]; simp only [mul_assoc]

theorem alg_hom_ne_zero_lem_9 (hC : AuxNs6158) (hK : IntermediateFieldAlgHomStruct k K) (ht : Transcendental k t)
    (hω : AuxStruct253 k K t ω d) {l : ι} (hl : d l ≤ 0) :
    d l = 0 ∧ ∃ c : k, c ≠ 0 ∧ ω l = algebraMap k K c := by
  have aux_sym_9449 := aux_ne_zero_lem_1125 ht
  have shift : ∀ e : ℤ, e ≤ 0 → t ^ e * (ω l * t ^ (-d l)) ∈ auxDef_11221 k K t := fun e he =>
    aux_mem_lem_2502 (aux_mem_lem_1988 hω (aux_lem_28105 t he)) (aux_mem_lem_1200 hω l)
  have hmem := shift (d l) hl
  rw [mul_left_comm, ← zpow_add₀ aux_sym_9449, add_neg_cancel, zpow_zero, mul_one] at hmem
  obtain ⟨c, hc⟩ := alg_hom_mem_lem_34 hC hK (aux_mem_lem_580 hω l) hmem
  have aux_sym_8036 := hω.indep.ne_zero l
  have hc0 : c ≠ 0 := by rintro rfl; exact aux_sym_8036 (by rw [← hc, map_zero])
  refine ⟨?_, c, hc0, hc.symm⟩
  by_contra hd
  have h_step_25680 := shift (d l + 1) (by omega)
  rw [mul_left_comm, ← zpow_add₀ aux_sym_9449, show d l + 1 + -d l = 1 by ring, zpow_one] at h_step_25680
  obtain ⟨e, he⟩ := alg_hom_mem_lem_34 hC hK (aux_mem_lem_2522 (aux_mem_lem_580 hω l) aux_mem_lem_1051) h_step_25680
  have : t = algebraMap k K (e / c) := by
    rw [map_div₀, he, hc]; field_simp
  exact ht (by rw [this]; exact isAlgebraic_algebraMap _)

theorem aux_eq_lem_11811 (hC : AuxNs6158) (hK : IntermediateFieldAlgHomStruct k K) (ht : Transcendental k t)
    (hω : AuxStruct253 k K t ω d) {l₁ l₂ : ι} (h₁ : d l₁ ≤ 0) (h₂ : d l₂ ≤ 0) : l₁ = l₂ := by
  by_contra aux_sym_8036
  obtain ⟨-, c₁, hc₁, e₁⟩ := alg_hom_ne_zero_lem_9 hC hK ht hω h₁
  obtain ⟨-, c₂, hc₂, e₂⟩ := alg_hom_ne_zero_lem_9 hC hK ht hω h₂
  have := aux_eq_zero_lem_20 hω.indep
    (fun l => (if l = l₁ then algebraMap k K c₂ else 0) + (if l = l₂ then -algebraMap k K c₁ else 0))
    (fun l => add_mem (by split_ifs; exacts [IntermediateField.algebraMap_mem _ _, zero_mem _])
      (by split_ifs; exacts [neg_mem (IntermediateField.algebraMap_mem _ _), zero_mem _]))
    (by simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, e₁, e₂]; ring) l₁
  simp [aux_sym_8036] at this
  exact hc₂ this

theorem aux_le_lem_7403 (ht : Transcendental k t) (hω : AuxStruct253 k K t ω d) : ∃ l, d l ≤ 0 := by
  by_contra hneg
  simp only [not_exists, not_le] at hneg
  obtain ⟨r, hr, h1⟩ := (sum_iff_lem_14 hω 1).1 aux_mem_lem_303
  obtain ⟨s, hs, h_step_48525⟩ := (aux_iff_lem_1944 hω 1).1 aux_mem_lem_2550
  have hg := aux_eq_zero_lem_20 hω.indep (fun l => r l - s l * t ^ (-d l))
    (fun l => sub_mem (hr l).aux_sym_208 (mul_mem (hs l).aux_sym_208 (aux_mem_lem_1607 t _))) (by
      show ∑ l, (r l - s l * t ^ (-d l)) * ω l = 0
      have : ∑ l, (r l - s l * t ^ (-d l)) * ω l = (∑ l, r l * ω l) - ∑ l, s l * (ω l * t ^ (-d l)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← h1, ← h_step_48525, sub_self])
  have hr0 : ∀ l, r l = 0 := by
    intro l
    obtain ⟨p, hp⟩ := hr l
    by_contra aux_sym_8036
    have hp0 : p ≠ 0 := by rintro rfl; exact aux_sym_8036 (by simp [hp])
    have hb : AuxNs314 k t (aeval t p * t ^ (-(-d l))) := by
      rw [neg_neg, ← hp, sub_eq_zero.mp (hg l), mul_assoc, ← zpow_add₀ (aux_ne_zero_lem_1125 ht),
        neg_add_cancel, zpow_zero, mul_one]
      exact hs l
    have := poly_le_of_aeval_lem_6 ht hp0 hb
    have := hneg l
    omega
  exact one_ne_zero (h1.trans (by simp [hr0]))

theorem aux_lem_14067 [CharZero k] (hC : AuxNs6158) (hK : IntermediateFieldAlgHomStruct k K) (ht : Transcendental k t)
    (hω : AuxStruct253 k K t ω d) : ∃ (ω' : ι → K) (l₀ : ι), TraceStruct k K t ω' d l₀ := by
  have aux_sym_9449 := aux_ne_zero_lem_1125 ht
  obtain ⟨l₀, hl₀⟩ := aux_le_lem_7403 ht hω
  obtain ⟨hd₀, c, hc, hωc⟩ := alg_hom_ne_zero_lem_9 hC hK ht hω hl₀
  have hpos : ∀ l, l ≠ l₀ → 0 < d l := fun l hl => by
    by_contra h; exact hl (aux_eq_lem_11811 hC hK ht hω (by omega) hl₀)
  have aux_sym_2555 : ∀ l, 0 ≤ d l := fun l => by
    by_cases hl : l = l₀
    · rw [hl, hd₀]
    · exact (hpos l hl).le
  let b := Module.Basis.mk hω.indep hω.span.ge
  have := Module.Free.of_basis b
  have aux_sym_6778 : ∀ l, ∃ q : k[X], (Algebra.trace k⟮t⟯ K (ω l) : K) = aeval t q ∧ (q.natDegree : ℤ) ≤ d l := by
    intro l
    obtain ⟨q, hq⟩ : AuxNs422 k t (Algebra.trace k⟮t⟯ K (ω l)) := by
      refine trace_of_sum_lem (AuxNs422 k t) (AuxNs422.aux_sym_256 t) (fun _ _ => AuxNs422.add) (fun _ h => h.aux_sym_208) b
        (e := fun _ => 1) (fun _ => one_ne_zero) (fun _ => one_mem _) fun i => ?_
      obtain ⟨r, hr, hx⟩ := (sum_iff_lem_14 hω _).1 (aux_mem_lem_2522 (aux_mem_lem_580 hω l) (aux_mem_lem_580 hω i))
      exact ⟨r, hr, by simpa [b] using hx⟩
    refine ⟨q, hq, ?_⟩
    by_cases aux_sym_2439 : q = 0
    · simp [aux_sym_2439, aux_sym_2555 l]
    refine poly_le_of_aeval_lem_6 ht aux_sym_2439 ?_
    have hT : ω l * t ^ (-d l) = (⟨t ^ (-d l), aux_mem_lem_1607 t _⟩ : k⟮t⟯) • ω l := by
      rw [smul_def, smul_eq_mul, mul_comm]
    have := trace_of_sum_lem (AuxNs314 k t) (AuxNs314.aux_sym_256 t) (fun _ _ => AuxNs314.add ht)
      (fun _ h => h.aux_sym_208) b (e := fun j => t ^ (-d j)) (fun _ => zpow_ne_zero _ aux_sym_9449)
      (fun _ => aux_mem_lem_1607 t _) (x := ω l * t ^ (-d l)) fun i => by
        obtain ⟨r, hr, hx⟩ := (aux_iff_lem_1944 hω _).1 (aux_mem_lem_2502 (aux_mem_lem_1200 hω l) (aux_mem_lem_1200 hω i))
        exact ⟨r, hr, by simpa [b] using hx⟩
    rw [hT, map_smul, smul_eq_mul] at this
    have e : ((⟨t ^ (-d l), aux_mem_lem_1607 t _⟩ * Algebra.trace k⟮t⟯ K (ω l) : k⟮t⟯) : K) =
        t ^ (-d l) * aeval t q := by rw [← hq]; rfl
    rw [e, mul_comm] at this; exact this
  choose q hq h_step_8192 using aux_sym_6778
  have : Nonempty ι := ⟨l₀⟩
  let u : ι → k[X] := fun l => if l = l₀ then C (c - 1) else C ((Fintype.card ι : k)⁻¹) * q l
  have hud : ∀ l, ((u l).natDegree : ℤ) ≤ d l := by
    intro l
    by_cases hl : l = l₀
    · simp only [u, hl, ↓reduceIte, natDegree_C, Nat.cast_zero, hd₀, le_refl]
    · simp only [u, hl, ↓reduceIte]; exact (Int.ofNat_le.mpr (natDegree_C_mul_le _ _)).trans (h_step_8192 l)
  let ω' : ι → K := fun l => ω l - aeval t (u l)
  have hc' : algebraMap k K c ≠ 0 := (map_ne_zero (algebraMap k K)).mpr hc
  have h_step_34764 : ω' l₀ = 1 := by simp [ω', u, hωc]
  have hrel : ∀ l, ω l = ω' l + aeval t (u l) * ω' l₀ := by
    intro l; rw [h_step_34764, mul_one]; simp [ω']
  have h_step_49645 : ∀ l, ω' l = ω l + aeval t (C (-c⁻¹) * u l) * ω l₀ := by
    intro l; simp only [ω', hωc, map_mul, aeval_C, map_neg, map_inv₀]; field_simp; ring
  have h_step_26873 : ⊤ ≤ Submodule.span k⟮t⟯ (Set.range ω') := by
    rw [← hω.span, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [hrel l]
    refine add_mem (Submodule.subset_span ⟨l, rfl⟩) ?_
    have : aeval t (u l) * ω' l₀ = (⟨aeval t (u l), aeval_mem_lem_8 t _⟩ : k⟮t⟯) • ω' l₀ := by
      rw [smul_def, smul_eq_mul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l₀, rfl⟩)
  have hindep : LinearIndependent k⟮t⟯ ω' :=
    linearIndependent_of_top_le_span_of_card_eq_finrank h_step_26873 (Module.finrank_eq_card_basis b).symm
  have hfin : ∀ x, x ∈ auxDef_12189 k K t ↔ ∃ p : ι → k[X], x = ∑ l, aeval t (p l) * ω' l := by
    intro x
    rw [poly_aeval_iff_lem_6, sum_iff_lem_14 hω]
    exact ⟨transfer (AuxNs422 k t) (AuxNs422.aux_sym_256 t) (fun _ _ => AuxNs422.add) (fun _ _ => AuxNs422.mul) l₀
        (fun l => ⟨u l, rfl⟩) hrel,
      transfer (AuxNs422 k t) (AuxNs422.aux_sym_256 t) (fun _ _ => AuxNs422.add) (fun _ _ => AuxNs422.mul) l₀
        (fun l => ⟨_, rfl⟩) h_step_49645⟩
  have hinf : ∀ x, x ∈ auxDef_11221 k K t ↔ ∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧
      (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * (ω' l * t ^ (-d l)) := by
    intro x
    rw [poly_aeval_iff_lem_3, aux_iff_lem_1944 hω]
    constructor
    · refine transfer (AuxNs314 k t) (AuxNs314.aux_sym_256 t) (fun _ _ => AuxNs314.add ht) (fun _ _ => AuxNs314.mul)
        l₀ (w := fun l => aeval t (u l) * t ^ (-d l)) (fun l => aeval_of_poly_lem_11 t (hud l)) fun l => ?_
      rw [hrel l, hd₀, h_step_34764, neg_zero, zpow_zero]; ring
    · refine transfer (AuxNs314 k t) (AuxNs314.aux_sym_256 t) (fun _ _ => AuxNs314.add ht) (fun _ _ => AuxNs314.mul)
        l₀ (w := fun l => aeval t (C (-c⁻¹) * u l) * t ^ (-d l))
        (fun l => aeval_of_poly_lem_11 t ((Int.ofNat_le.mpr (natDegree_C_mul_le _ _)).trans (hud l)))
        fun l => ?_
      rw [h_step_49645 l, hd₀, neg_zero, zpow_zero]; ring
  refine ⟨ω', l₀, ⟨⟨hindep, top_le_iff.mp h_step_26873, hfin, hinf⟩, h_step_34764, hd₀, hpos, fun l hl => ?_⟩⟩
  have hn : ((Fintype.card ι : ℕ) : k⟮t⟯) ≠ 0 := by
    intro h
    have h' := congrArg (algebraMap k⟮t⟯ K) h
    rw [map_natCast, map_zero] at h'
    have : ((Fintype.card ι : ℕ) : k) = 0 := (algebraMap k K).injective (by rw [map_natCast, map_zero]; exact h')
    exact Fintype.card_ne_zero (Nat.cast_eq_zero.mp this)
  have hu : aeval t (u l) = algebraMap k⟮t⟯ K (Algebra.trace k⟮t⟯ K (ω l) / (Fintype.card ι : k⟮t⟯)) := by
    rw [map_div₀, map_natCast, IntermediateField.algebraMap_apply, hq l]
    simp only [u, hl, ↓reduceIte, map_mul, aeval_C, map_inv₀, map_natCast]
    ring
  show Algebra.trace k⟮t⟯ K (ω l - aeval t (u l)) = 0
  rw [hu, map_sub, Algebra.trace_algebraMap, Module.finrank_eq_card_basis b, nsmul_eq_mul,
    mul_div_cancel₀ _ hn, sub_self]

end Basis

end AuxNs5365

open AuxNs5365 in
theorem aux_lem_16336 : AuxNs5365 := by
  intro hC k K _ _ _ _ hK t ht m ω d hω
  obtain ⟨ω', l₀, h⟩ := aux_lem_14067 hC hK ht hω
  exact ⟨ω', d, l₀, h⟩

end aux_sym_5167.aux_sym_9420
