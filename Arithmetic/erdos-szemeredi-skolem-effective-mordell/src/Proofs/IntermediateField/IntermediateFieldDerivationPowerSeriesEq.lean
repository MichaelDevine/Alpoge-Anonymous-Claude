module
public import Proofs.Finset.FinsetCoeffSum2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open AuxNs3019.AuxNs6255 Finset PowerSeries

namespace AuxNs2778

section Leibniz
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R)

theorem sum_eq_of_finset_lem_65 {α : Type} (s : Finset α) (g : α → R) (n : ℕ) :
    (⇑D)^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, (⇑D)^[n] (g a) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem aux_eq_lem_95 (n : ℕ) (a b : R) :
    (⇑D)^[n] (a * b) = ∑ aux_sym_9412 ∈ antidiagonal n, n.choose aux_sym_9412.1 • ((⇑D)^[aux_sym_9412.1] a * (⇑D)^[aux_sym_9412.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => (⇑D)^[i] a * (⇑D)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_eq_mul,
      smul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun aux_sym_9412 hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

end Leibniz

section Taylor
variable {k R : Type} [CommRing k] [Field R] [CharZero R] [Algebra k R] (D : Derivation k R R)

def aux_decl_174 (f : R) : PowerSeries R := PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • (⇑D)^[n] f

theorem coeff_eq_lem_60 (f : R) (n : ℕ) : coeff n (aux_decl_174 D f) = ((n.factorial : ℚ)⁻¹) • (⇑D)^[n] f :=
  coeff_mk _ _

theorem aux_eq_lem_9444 {c : R} (hc : D c = 0) : aux_decl_174 D c = C c := by
  ext (_ | n)
  · simp [coeff_eq_lem_60]
  · simp [coeff_eq_lem_60, Function.iterate_succ_apply, hc]

theorem aux_eq_lem_11552 (f g : R) : aux_decl_174 D (f + g) = aux_decl_174 D f + aux_decl_174 D g := by
  ext n
  simp [coeff_eq_lem_60, iterate_map_add, smul_add]

theorem aux_eq_lem_155 (f g : R) : aux_decl_174 D (f * g) = aux_decl_174 D f * aux_decl_174 D g := by
  ext n
  rw [coeff_mul, coeff_eq_lem_60, aux_eq_lem_95, smul_sum]
  refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
  obtain rfl : i + j = n := mem_antidiagonal.1 hij
  have h : ((i + j).choose j : R) * i.factorial * j.factorial = (i + j).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hi : (i.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose j : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  simp only [coeff_eq_lem_60, Rat.smul_def, nsmul_eq_mul, Rat.cast_inv, Rat.cast_natCast]
  rw [Nat.choose_symm_add, ← h]
  field_simp

def powerSeriesDef_23 : R →+* PowerSeries R where
  toFun := aux_decl_174 D
  map_one' := aux_eq_lem_9444 D D.map_one_eq_zero
  map_mul' := aux_eq_lem_155 D
  map_zero' := (aux_eq_lem_9444 D (map_zero D)).trans (map_zero C)
  map_add' := aux_eq_lem_11552 D

end Taylor

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)}

theorem aux_eq_lem_3956 (p : 𝓑.AuxNs73 ⊕ ι) (f : K) (n : ℕ) :
    (⇑(P.pd p))^[n] (P.x p f) = P.x p ((⇑𝓑.D)^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, P.fld_2950, ↓reduceIte]

theorem aux_eq_zero_lem_943 {p q : 𝓑.AuxNs73 ⊕ ι} (h : p ≠ q) (f : K) : P.pd p (P.x q f) = 0 := by
  simp [P.fld_2950, h]

theorem power_series_eq_lem_3 (p : 𝓑.AuxNs73 ⊕ ι) (f : K) : aux_decl_174 (P.pd p) (P.x p f) = PowerSeries.mk (auxDef_7523 P p f) := by
  ext n
  rw [coeff_eq_lem_60, coeff_mk, auxDef_7523, aux_eq_lem_3956]

theorem power_series_eq_lem_9 (p : 𝓑.AuxNs73 ⊕ ι) : PowerSeries.mk (auxDef_7523 P p 𝓑.t) = X + C (P.x p 𝓑.t) := by
  ext (_ | _ | n)
  · simp [auxDef_7523]
  · simp [auxDef_7523, 𝓑.fld_969]
  · simp [auxDef_7523, Function.iterate_succ_apply, 𝓑.fld_969, coeff_X]

theorem sum_eq_lem_511 [CharZero k] (𝓑 : AuxNs143 k K) : ∑ l, 𝓑.dual l * 𝓑.ω l = 1 := by
  classical
  open IntermediateField in
  have : CharZero k⟮𝓑.t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮𝓑.t⟯).injective
  have : FiniteDimensional k⟮𝓑.t⟯ K := 𝓑.ω.finiteDimensional_of_finite
  have h_step_24246 : ∀ (v : K) l, 𝓑.ω.repr v l = Algebra.trace k⟮𝓑.t⟯ K (v * 𝓑.dual l) := by
    intro v l
    conv_rhs => rw [← 𝓑.ω.sum_repr v]
    simp only [sum_mul, map_sum, smul_mul_assoc, LinearMap.map_smul, 𝓑.aux_sym_1202, smul_eq_mul, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have aux_sym_6778 : ∀ y : K, Algebra.trace k⟮𝓑.t⟯ K (y * ∑ l, 𝓑.dual l * 𝓑.ω l) = Algebra.trace k⟮𝓑.t⟯ K y := by
    intro y
    rw [Algebra.trace_eq_matrix_trace 𝓑.ω y, Matrix.trace]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, h_step_24246, mul_sum, map_sum]
    exact sum_congr rfl fun l _ => by ring_nf
  by_contra aux_sym_8036
  have h0 := aux_sym_6778 (∑ l, 𝓑.dual l * 𝓑.ω l - 1)⁻¹
  rw [← sub_eq_zero, ← map_sub, ← mul_sub_one, inv_mul_cancel₀ (sub_ne_zero.2 aux_sym_8036), ← map_one (algebraMap k⟮𝓑.t⟯ K),
    Algebra.trace_algebraMap, Module.finrank_eq_card_basis 𝓑.ω, nsmul_eq_mul, mul_one] at h0
  exact (Nat.cast_ne_zero.2 (Fintype.card_ne_zero)) h0

end Points

section Series
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} {Y : AuxNs447 P}

def AuxNs6321 (𝒪 : AuxNs2209 Y) (p : 𝓑.AuxNs73 ⊕ ι) (f : Y.E) (F : PowerSeries P.L) : Prop :=
  ∃ h : f ∈ 𝒪.O (𝒪.pt p), 𝒪.aux_sym_5695 p ⟨f, h⟩ = F

variable {𝒪 : AuxNs2209 Y} {p : 𝓑.AuxNs73 ⊕ ι} {f g : Y.E} {F G : PowerSeries P.L}

theorem AuxNs6321.aux_sym_213 (h : AuxNs6321 𝒪 p f F) (n : ℕ) : 𝒪.coeff p n f = coeff n F := by
  obtain ⟨hf, rfl⟩ := h
  simp [AuxNs2209.coeff, hf]

theorem AuxNs6321.aux_lem_392 (hF : AuxNs6321 𝒪 p f F) (hG : AuxNs6321 𝒪 p f G) : F = G := by
  obtain ⟨_, rfl⟩ := hF
  obtain ⟨_, rfl⟩ := hG
  rfl

theorem AuxNs6321.add (hf : AuxNs6321 𝒪 p f F) (hg : AuxNs6321 𝒪 p g G) : AuxNs6321 𝒪 p (f + g) (F + G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨add_mem hf hg, map_add (𝒪.aux_sym_5695 p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem AuxNs6321.aux_sym_60 (hf : AuxNs6321 𝒪 p f F) (hg : AuxNs6321 𝒪 p g G) : AuxNs6321 𝒪 p (f - g) (F - G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨sub_mem hf hg, map_sub (𝒪.aux_sym_5695 p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem AuxNs6321.mul (hf : AuxNs6321 𝒪 p f F) (hg : AuxNs6321 𝒪 p g G) : AuxNs6321 𝒪 p (f * g) (F * G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨mul_mem hf hg, map_mul (𝒪.aux_sym_5695 p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem AuxNs6321.smul (c : P.L) (hf : AuxNs6321 𝒪 p f F) : AuxNs6321 𝒪 p (c • f) (c • F) := by
  obtain ⟨hf, rfl⟩ := hf
  exact ⟨Subalgebra.smul_mem _ hf c, map_smul (𝒪.aux_sym_5695 p) c ⟨f, hf⟩⟩

theorem aux_lem_26486 : AuxNs6321 𝒪 p 1 1 := ⟨one_mem _, map_one _⟩

theorem alg_hom_lem_29 (c : P.L) : AuxNs6321 𝒪 p (algebraMap P.L Y.E c) (C c) :=
  ⟨Subalgebra.algebraMap_mem _ c, ((𝒪.aux_sym_5695 p).commutes c).trans (by simp)⟩

theorem AuxNs6321.pow (hf : AuxNs6321 𝒪 p f F) (N : ℕ) : AuxNs6321 𝒪 p (f ^ N) (F ^ N) := by
  induction N with
  | zero => simpa using (aux_lem_26486 : AuxNs6321 𝒪 p 1 1)
  | succ N ih => simpa [pow_succ] using ih.mul hf

theorem AuxNs6321.aux_sym_39 {α : Type} (s : Finset α) {f : α → Y.E} {F : α → PowerSeries P.L}
    (h : ∀ a ∈ s, AuxNs6321 𝒪 p (f a) (F a)) : AuxNs6321 𝒪 p (∑ a ∈ s, f a) (∑ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨zero_mem _, map_zero _⟩
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

variable (𝒪 p)

theorem aux_lem_15943 : AuxNs6321 𝒪 p (Y.aux_sym_350 p) X := ⟨𝒪.aux_sym_5673 p, 𝒪.power_series_fld p⟩

theorem power_series_lem_4 (l : Fin (𝓑.m + 1)) :
    AuxNs6321 𝒪 p (Y.y (𝓑.ω l)) (PowerSeries.mk (auxDef_7523 P p (𝓑.ω l))) :=
  ⟨𝒪.aux_sym_6496 p l, by ext n; rw [𝒪.power_series_coeff_fld, coeff_mk, auxDef_7523]⟩

theorem aux_lem_19371 (q : 𝓑.AuxNs73 ⊕ ι) :
    AuxNs6321 𝒪 p (Y.aux_sym_350 q) (X + C (P.x p 𝓑.t - P.x q 𝓑.t)) := by
  have : Y.aux_sym_350 q = Y.aux_sym_350 p + algebraMap P.L Y.E (P.x p 𝓑.t - P.x q 𝓑.t) := by
    simp only [AuxNs447.aux_sym_350, map_sub]
    ring
  rw [this]
  exact (aux_lem_15943 𝒪 p).add (alg_hom_lem_29 _)

theorem aux_eq_lem_10206 {q : 𝓑.AuxNs73 ⊕ ι} (h : p ≠ q) :
    ∃ G, AuxNs6321 𝒪 p (Y.aux_sym_350 q)⁻¹ G ∧ G * (X + C (P.x p 𝓑.t - P.x q 𝓑.t)) = 1 := by
  have hG : AuxNs6321 𝒪 p (Y.aux_sym_350 q)⁻¹ _ := ⟨𝒪.inv_mem p q h, rfl⟩
  refine ⟨_, hG, ?_⟩
  have h1 := hG.mul (aux_lem_19371 𝒪 p q)
  rw [inv_mul_cancel₀ (𝒪.fld_1275 q)] at h1
  exact h1.aux_lem_392 aux_lem_26486

variable {𝒪 p}

theorem AuxNs6321.aux_lem_20423 (h : AuxNs6321 𝒪 p f (X * G)) : AuxNs6321 𝒪 p (f / Y.aux_sym_350 p) G := by
  obtain ⟨hf, hfG⟩ := h
  have hmem := 𝒪.div_mem p ⟨f, hf⟩ (by rw [hfG]; simp)
  have h0 : AuxNs6321 𝒪 p (f / Y.aux_sym_350 p) (𝒪.aux_sym_5695 p ⟨_, hmem⟩) := ⟨hmem, rfl⟩
  have h1 := h0.mul (aux_lem_15943 𝒪 p)
  rw [div_mul_cancel₀ _ (𝒪.fld_1275 p)] at h1
  refine ⟨hmem, mul_right_cancel₀ (X_ne_zero (R := P.L)) ?_⟩
  rw [(h1.aux_lem_392 ⟨hf, hfG⟩), mul_comm]

theorem AuxNs6321.power_series_lem_9 : ∀ (N : ℕ) {G : PowerSeries P.L}, AuxNs6321 𝒪 p f (X ^ N * G) →
    AuxNs6321 𝒪 p (f / Y.aux_sym_350 p ^ N) G
  | 0, _, h => by simpa using h
  | N + 1, G, h => by
    have := (AuxNs6321.power_series_lem_9 N (G := X * G) (by rwa [← mul_assoc, ← pow_succ])).aux_lem_20423
    rwa [div_div, ← pow_succ] at this

end Series

section DerivationMvpolyNs25
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} {Y : AuxNs447 P}

theorem aux_lem_10219 (j : 𝓑.AuxNs73 ⊕ ι) (c : P.L) {g : Y.E} (hg : Y.pd j g = 0) : Y.pd j (c • g) = P.pd j c • g := by
  rw [Algebra.smul_def, Derivation.leibniz, hg, smul_zero, zero_add, Y.alg_hom_fld_35, smul_eq_mul, Algebra.smul_def,
    mul_comm]

theorem aux_eq_lem_13435 (j : 𝓑.AuxNs73 ⊕ ι) (c : P.L) {g : Y.E} (hg : Y.pd j g = 0) (n : ℕ) :
    (⇑(Y.pd j))^[n] (c • g) = ((⇑(P.pd j))^[n] c) • g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, aux_lem_10219 j _ hg, Function.iterate_succ_apply']

theorem alg_hom_eq_lem_123 (j p : 𝓑.AuxNs73 ⊕ ι) : Y.pd j (Y.aux_sym_350 p) = -algebraMap P.L Y.E (P.pd j (P.x p 𝓑.t)) := by
  rw [AuxNs447.aux_sym_350, map_sub, Y.fld_897, Y.alg_hom_fld_35, zero_sub]

theorem aux_eq_lem_7043 {j p : 𝓑.AuxNs73 ⊕ ι} (h : Y.pd j (Y.aux_sym_350 p) = -1) (s : ℕ) :
    (⇑(Y.pd j))^[s] (Y.aux_sym_350 p)⁻¹ = s.factorial • (Y.aux_sym_350 p)⁻¹ ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz_inv, h]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    push_cast
    ring

theorem aux_eq_zero_lem_369 (l : ι) (q : 𝓑.AuxNs73) : Y.pd (.inr l) (Y.kernel (.inl q)) = 0 := by
  have aux_sym_8036 : (Sum.inr l : 𝓑.AuxNs73 ⊕ ι) ≠ .inl q := Sum.inr_ne_inl
  rw [AuxNs447.kernel, Derivation.leibniz_div, map_sum, alg_hom_eq_lem_123, aux_eq_zero_lem_943 aux_sym_8036]
  simp [aux_lem_10219 _ _ (Y.fld_897 _ _), aux_eq_zero_lem_943 aux_sym_8036]

theorem aux_sym_6068 (l : ι) (n : ℕ) : Y.aux_sym_308 l n = ∑ l', ∑ r ∈ range (n + 1), auxDef_7523 P (.inr l) (𝓑.dual l') r •
    (Y.y (𝓑.ω l') * (Y.aux_sym_350 (.inr l))⁻¹ ^ (n - r + 1)) - ∑ j, auxDef_1456 P l n j • Y.kernel (.inl j) := by
  have hD : Y.pd (.inr l) (Y.aux_sym_350 (.inr l)) = -1 := by
    rw [alg_hom_eq_lem_123, P.fld_2950]
    simp [𝓑.fld_969]
  have hA : ∀ r, (⇑(Y.pd (.inr l)))^[r] (∑ l', P.x (.inr l) (𝓑.dual l') • Y.y (𝓑.ω l')) =
      ∑ l', P.x (.inr l) ((⇑𝓑.D)^[r] (𝓑.dual l')) • Y.y (𝓑.ω l') := fun r => by
    rw [sum_eq_of_finset_lem_65]
    exact sum_congr rfl fun l' _ => by rw [aux_eq_lem_13435 _ _ (Y.fld_897 _ _), aux_eq_lem_3956]
  rw [AuxNs447.aux_sym_308, iterate_map_sub, sum_eq_of_finset_lem_65, AuxNs447.kernel, div_eq_mul_inv, aux_eq_lem_95,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sub]
  simp only [hA, aux_eq_lem_7043 hD, aux_eq_lem_13435 _ _ (aux_eq_zero_lem_369 l _)]
  congr 1
  · simp only [sum_mul, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
    have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have h : (n.choose r : Y.E) * r.factorial * (n - r).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
    have h1 : (r.factorial : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2 : ((n - r).factorial : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h3 : (n.choose r : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hr).ne'
    simp only [auxDef_7523, Algebra.smul_def, map_mul, map_inv₀, map_natCast, eq_natCast]
    rw [← h]
    field_simp
  · rw [smul_sum]
    exact sum_congr rfl fun j _ => by rw [auxDef_1456, smul_assoc]

end DerivationMvpolyNs25

section Expansion
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} {Y : AuxNs447 P}

theorem power_series_eq_lem_28 {δ : P.L} {G : PowerSeries P.L} (hG : G * (X + C δ) = 1) (N : ℕ) :
    G ^ (N + 1) = PowerSeries.mk (auxDef_13488 P δ (N + 1)) := by
  have hδ : δ ≠ 0 := by
    rintro rfl
    have := congrArg constantCoeff hG
    simp at this
  have h0 := congrArg (rescale (-δ⁻¹)) (mk_add_choose_mul_one_sub_pow_eq_one (S := P.L) (d := N))
  rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h0
  have hH : PowerSeries.mk (auxDef_13488 P δ (N + 1)) =
      C (δ⁻¹ ^ (N + 1)) * rescale (-δ⁻¹) (PowerSeries.mk fun b => ((N + b).choose N : P.L)) := by
    ext b
    rw [coeff_mk, coeff_C_mul, coeff_rescale, coeff_mk, auxDef_13488, Nat.choose_symm_add,
      show N + 1 + b - 1 = N + b by omega]
    ring
  have hX : (X + C δ) ^ (N + 1) = C (δ ^ (N + 1)) * (1 - C (-δ⁻¹) * X) ^ (N + 1) := by
    rw [map_pow, ← mul_pow, mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hδ, map_neg,
      map_one]
    ring
  have h_step_37984 : PowerSeries.mk (auxDef_13488 P δ (N + 1)) * (X + C δ) ^ (N + 1) = 1 := by
    rw [hH, hX, mul_mul_mul_comm, ← map_mul, ← mul_pow, inv_mul_cancel₀ hδ, one_pow, map_one, one_mul, h0]
  calc G ^ (N + 1) = G ^ (N + 1) * (PowerSeries.mk (auxDef_13488 P δ (N + 1)) * (X + C δ) ^ (N + 1)) := by
        rw [h_step_37984, mul_one]
    _ = PowerSeries.mk (auxDef_13488 P δ (N + 1)) * (G * (X + C δ)) ^ (N + 1) := by rw [mul_pow]; ring
    _ = PowerSeries.mk (auxDef_13488 P δ (N + 1)) := by rw [hG, one_pow, mul_one]

theorem aux_lem_21524 (𝒪 : AuxNs2209 Y) (i : ι) (q : 𝓑.AuxNs73) :
    AuxNs6321 𝒪 (.inr i) (Y.kernel (.inl q)) (aux_decl_174 (P.pd (.inr i)) (sumDef_237 P i q)) := by
  have aux_sym_8036 : (Sum.inr i : 𝓑.AuxNs73 ⊕ ι) ≠ .inl q := Sum.inr_ne_inl
  obtain ⟨G, hG, hGX⟩ := aux_eq_lem_10206 𝒪 (.inr i) aux_sym_8036
  have hδ : P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t ≠ 0 := by
    intro h
    have := congrArg constantCoeff hGX
    simp [h] at this
  have hk := (AuxNs6321.aux_sym_39 univ fun l _ =>
    (power_series_lem_4 𝒪 (.inr i) l).smul (P.x (.inl q) (𝓑.dual l))).mul hG
  rw [← div_eq_mul_inv, ← AuxNs447.kernel] at hk
  convert hk using 1
  have hc : ∀ f, aux_decl_174 (P.pd (.inr i)) (P.x (.inl q) f) = C (P.x (.inl q) f) :=
    fun f => aux_eq_lem_9444 _ (aux_eq_zero_lem_943 aux_sym_8036 f)
  have aux_sym_8200 : aux_decl_174 (P.pd (.inr i)) (sumDef_237 P i q) * (X + C (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)) =
      ∑ l, P.x (.inl q) (𝓑.dual l) • PowerSeries.mk (auxDef_7523 P (.inr i) (𝓑.ω l)) := by
    have e1 := map_mul (powerSeriesDef_23 (P.pd (.inr i))) (sumDef_237 P i q) (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)
    rw [sumDef_237, div_mul_cancel₀ _ hδ, map_sum, map_sub] at e1
    simp only [map_mul] at e1
    change _ = aux_decl_174 _ _ * (aux_decl_174 _ _ - aux_decl_174 _ _) at e1
    rw [hc, power_series_eq_lem_3, power_series_eq_lem_9] at e1
    rw [← sumDef_237] at e1
    rw [map_sub, ← add_sub_assoc, ← e1]
    refine sum_congr rfl fun l _ => ?_
    change aux_decl_174 _ _ * aux_decl_174 _ _ = _
    rw [hc, power_series_eq_lem_3, smul_eq_C_mul]
  calc aux_decl_174 (P.pd (.inr i)) (sumDef_237 P i q)
      = aux_decl_174 (P.pd (.inr i)) (sumDef_237 P i q) * ((X + C (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)) * G) := by
        rw [mul_comm _ G, hGX, mul_one]
    _ = _ := by rw [← mul_assoc, aux_sym_8200]

end Expansion

section auxDef_10291
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type}
  [DecidableEq ι] {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} {Y : AuxNs447 P}

theorem coeff_eq_lem_27 (𝒪 : AuxNs2209 Y) {l i : ι} (hli : l ≠ i) (n j : ℕ) :
    𝒪.coeff (.inr i) j (Y.auxDef_2833 l n i) = sumDef_20 P l n i j := by
  have aux_sym_8036 : (Sum.inr i : 𝓑.AuxNs73 ⊕ ι) ≠ .inr l := fun h => hli (Sum.inr_injective h).symm
  obtain ⟨G, hG, hGX⟩ := aux_eq_lem_10206 𝒪 (.inr i) aux_sym_8036
  have hs := (AuxNs6321.aux_sym_39 univ fun l' _ => AuxNs6321.aux_sym_39 (range (n + 1)) fun r _ =>
      ((power_series_lem_4 𝒪 (.inr i) l').mul (hG.pow (n - r + 1))).smul
        (auxDef_7523 P (.inr l) (𝓑.dual l') r)).aux_sym_60
    (AuxNs6321.aux_sym_39 univ fun q _ => (aux_lem_21524 𝒪 i q).smul (auxDef_1456 P l n q))
  rw [← aux_sym_6068] at hs
  simp only [AuxNs447.auxDef_2833, hli, ↓reduceIte, sub_zero, hs.aux_sym_213, sumDef_20]
  simp only [map_sub, map_sum, coeff_smul, smul_eq_mul, coeff_eq_lem_60, power_series_eq_lem_28 hGX, coeff_mul,
    coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem coeff_eq_lem_180 [CharZero k] (𝒪 : AuxNs2209 Y) (i : ι) (n j : ℕ) :
    𝒪.coeff (.inr i) j (Y.auxDef_2833 i n i) = sumDef_20 P i n i j := by
  have hπ : Y.aux_sym_350 (.inr i) ≠ 0 := 𝒪.fld_1275 _
  set T := fun f => PowerSeries.mk (auxDef_7523 P (.inr i) f) with hT
  set Q := ∑ q, auxDef_1456 P i n q • (X ^ (n + 1) * aux_decl_174 (P.pd (.inr i)) (sumDef_237 P i q)) with hQ
  set F := (∑ l', ∑ r ∈ range (n + 1), auxDef_7523 P (.inr i) (𝓑.dual l') r • (T (𝓑.ω l') * X ^ r)) - Q - 1
    with hF
  have hs : AuxNs6321 𝒪 (.inr i) (Y.aux_sym_350 (.inr i) ^ (n + 1) * Y.auxDef_2833 i n i) F := by
    have h := ((AuxNs6321.aux_sym_39 univ fun l' _ => AuxNs6321.aux_sym_39 (range (n + 1)) fun r _ =>
      ((power_series_lem_4 𝒪 (.inr i) l').mul ((aux_lem_15943 𝒪 (.inr i)).pow r)).smul
        (auxDef_7523 P (.inr i) (𝓑.dual l') r)).aux_sym_60
      (AuxNs6321.aux_sym_39 univ fun q _ => (((aux_lem_15943 𝒪 (.inr i)).pow (n + 1)).mul
        (aux_lem_21524 𝒪 i q)).smul (auxDef_1456 P i n q))).aux_sym_60 aux_lem_26486
    convert h using 1
    simp only [AuxNs447.auxDef_2833, ↓reduceIte, aux_sym_6068, mul_sub, mul_sum, mul_smul_comm]
    congr 1
    · congr 1
      refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
      have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
      rw [show n + 1 = r + (n - r + 1) by omega, pow_add, inv_pow]
      field_simp
    · rw [← mul_pow, mul_inv_cancel₀ hπ, one_pow]
  have h_step_35907 : ∀ l', X ^ (n + 1) ∣ T (𝓑.dual l') -
      ∑ r ∈ range (n + 1), C (auxDef_7523 P (.inr i) (𝓑.dual l') r) * X ^ r := by
    intro l'
    rw [X_pow_dvd_iff]
    intro m hm
    simp [hT, mem_range.2 hm]
  have aux_sym_3753 : ∑ l', T (𝓑.dual l') * T (𝓑.ω l') = 1 := by
    have e := congrArg (powerSeriesDef_23 (P.pd (.inr i)) ∘ P.x (.inr i)) (sum_eq_lem_511 𝓑)
    simp only [Function.comp_apply, map_sum, map_mul, map_one] at e
    rw [← e]
    exact sum_congr rfl fun l' _ => by simp only [hT]; rw [← power_series_eq_lem_3, ← power_series_eq_lem_3]; rfl
  have hdvd : X ^ (n + 1) ∣ F := by
    have e : F = ∑ l', (∑ r ∈ range (n + 1), C (auxDef_7523 P (.inr i) (𝓑.dual l') r) * X ^ r -
        T (𝓑.dual l')) * T (𝓑.ω l') - Q := by
      simp only [hF, sub_mul, sum_sub_distrib, aux_sym_3753, sum_mul]
      rw [sub_right_comm]
      congr 2
      exact sum_congr rfl fun l' _ => sum_congr rfl fun r _ => by rw [smul_eq_C_mul]; ring
    rw [e]
    refine dvd_sub (dvd_sum fun l' _ => dvd_mul_of_dvd_left ?_ _) (dvd_sum fun q _ => ?_)
    · rw [← dvd_neg, neg_sub]
      exact h_step_35907 l'
    · rw [smul_eq_C_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨F', hF'⟩ := hdvd
  have h := (hF' ▸ hs).power_series_lem_9 (n + 1)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hπ)] at h
  rw [h.aux_sym_213, ← coeff_X_pow_mul F' (n + 1) j, ← hF', hF, hQ, sumDef_20]
  simp only [↓reduceIte, map_sub, map_sum, coeff_smul, smul_eq_mul, coeff_X_pow_mul, coeff_eq_lem_60, coeff_one,
    hT, coeff_mul_X_pow', coeff_mk]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
  congr 1
  refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
  have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
  have hle : r ≤ j + (n + 1) := by omega
  simp only [hle, ↓reduceIte, show j + (n + 1) - r = j + n + 1 - r by omega]

end auxDef_10291

end AuxNs2778

open AuxNs2778 in
theorem aux_lem_16149 : AuxNs2778 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y 𝒪 l n i j
  by_cases h : l = i
  · subst h
    exact coeff_eq_lem_180 𝒪 l n j
  · exact coeff_eq_lem_27 𝒪 h n j

end aux_sym_5167.aux_sym_9420
