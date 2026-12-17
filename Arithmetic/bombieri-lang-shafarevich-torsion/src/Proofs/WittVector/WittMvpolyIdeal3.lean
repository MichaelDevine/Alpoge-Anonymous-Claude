module
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe2
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_9444
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep h_step_5712 : ι → ℕ} {K : Type} [Field K]

def aux_sym_362 (h : ∀ l, h_step_5712 l ≤ dep l) (v : aux_sym_384 h_step_5712) : aux_sym_384 dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩

theorem aux_injective_lem_362 (h : ∀ l, h_step_5712 l ≤ dep l) : Function.Injective (aux_sym_362 h) :=
  fun _ _ huv => Subtype.ext (congrArg (fun w : aux_sym_384 dep => w.1) huv)

variable (p) in
def aux_sym_5895 (h : ∀ l, h_step_5712 l ≤ dep l) : aux_sym_87 h_step_5712 →+ aux_sym_87 dep :=
  up (aux_sym_362 h) fun v => p ^ (dep v.1.1 - h_step_5712 v.1.1)

theorem aux_injective_lem_221 (h : ∀ l, h_step_5712 l ≤ dep l) : Function.Injective (aux_sym_5895 p h) :=
  aux_injective_lem_230 (aux_injective_lem_362 h) fun _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem aux_eq_lem_14468 (h : ∀ l, h_step_5712 l ≤ dep l) (a : aux_sym_87 h_step_5712) : aux_sym_377 p 1 (aux_sym_5895 p h a) = aux_sym_377 p 1 a := by
  refine finsupp_eq_lem_128 (fun v => ?_) a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : (p : ℝ) ^ dep v.1.1 = (p : ℝ) ^ (dep v.1.1 - h_step_5712 v.1.1) * (p : ℝ) ^ h_step_5712 v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (h _)]
  simp only [Pi.one_apply, one_mul, aux_sym_3308, aux_sym_362, Nat.cast_pow]
  rw [hd]
  field_simp

def aux_decl_417 (h0 : ∀ l, 1 ≤ dep l) (l : ι) : aux_sym_384 dep := ⟨(l, 0), h0 l⟩

theorem finsupp_lem_33 (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    aux_sym_377 p 1 (up (aux_decl_417 h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (finsupp_eq_lem_128 (w := 1) (fun l => ?_) a).trans ?_
  · have hd : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (h0 l)]
    simp only [Pi.one_apply, one_mul, aux_sym_3308, aux_decl_417, Nat.cast_pow]
    rw [hd, zero_add, pow_one]
    field_simp
  · simp [Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
theorem sum_le_lem_215 [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l) {S : ℕ}
    (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧ (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact h0 k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hS ⊢
    rw [Function.update_self,
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    omega

theorem aux_eq_lem_6676 {S : Type} [CommRing S] (i : ι → ℕ) (x y : aux_sym_3628 p ι S) :
    aux_sym_3628.aux_decl_111 i (x + y) = aux_sym_3628.aux_decl_111 i x + aux_sym_3628.aux_decl_111 i y := by
  funext l
  exact iterate_map_add (WittVector.frobenius (p := p) (R := S)) (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem coeff_lem_88 {A : Type} [CommRing A] (v : aux_sym_384 dep) : (aux_sym_3790 p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [aux_sym_3790, WittVector.coeff_mk, v.2, dite_true]
  rfl

variable {h : ∀ l, h_step_5712 l ≤ dep l} {φ : AuxStruct4 K h_step_5712 →ₐ[K] AuxStruct4 K dep}

theorem aux_lem_7174 (hφ : ∀ v, φ (X v) = X (aux_sym_362 h v) ^ p ^ (dep v.1.1 - h_step_5712 v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : aux_sym_3628 p ι S) (Q : AuxStruct4 K h_step_5712) :
    ev K dep z (φ Q) = ev K h_step_5712 (aux_sym_3628.aux_decl_111 (fun l => dep l - h_step_5712 l) z) Q := by
  have : (ev K dep z).comp φ = ev K h_step_5712 (aux_sym_3628.aux_decl_111 (fun l => dep l - h_step_5712 l) z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, hφ, map_pow, aux_lem_23598, aux_lem_23598, aux_sym_3628.aux_decl_111, WittVector.iterate_frobenius_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem ring_hom_eq_lem_69 (R : AuxStruct4 K dep) :
    ev K dep (aux_sym_3628.map (C : AuxStruct4 K dep →+* AuxStruct4 (AuxStruct4 K dep) dep) (aux_sym_3790 p dep K)) R = C R := by
  have := aux_eq_lem_16167 (IsScalarTower.toAlgHom K (AuxStruct4 K dep) (AuxStruct4 (AuxStruct4 K dep) dep)) (aux_sym_3790 p dep K) R
  rw [aux_eq_lem_5603] at this
  exact this.symm

theorem aux_lem_20335 [CharP K p] (hφ : ∀ v, φ (X v) = X (aux_sym_362 h v) ^ p ^ (dep v.1.1 - h_step_5712 v.1.1)) (Q : AuxStruct4 K h_step_5712)
    {s : Finset (aux_sym_87 h_step_5712)} (hs : (aux_sym_1175 p h_step_5712 K Q).support ⊆ s) :
    aux_sym_1175 p dep K (φ Q) = ∑ I ∈ s, monomial (aux_sym_5895 p h I) (φ (D p K I Q)) := by
  rw [aux_sym_1175, aux_lem_7174 hφ, aux_eq_lem_6676, aux_decl_174 _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : ev K h_step_5712 (aux_sym_3628.aux_decl_111 (fun l => dep l - h_step_5712 l) (aux_sym_3790 p dep (AuxStruct4 K dep))) (monomial I 1) =
      monomial (aux_sym_5895 p h I) 1 := by
    refine eq_of_mvpoly_alg_hom_lem_8 (fun v => ?_) I
    rw [aux_lem_23598, aux_sym_3628.aux_decl_111, WittVector.iterate_frobenius_coeff, ← coeff_lem_88 (p := p) (aux_sym_362 h v)]
    rfl
  rw [hm, ← aux_lem_7174 hφ, ring_hom_eq_lem_69, C_mul_monomial, mul_one]

theorem aux_sym_150 [CharP K p] (hφ : ∀ v, φ (X v) = X (aux_sym_362 h v) ^ p ^ (dep v.1.1 - h_step_5712 v.1.1)) (I : aux_sym_87 h_step_5712)
    (Q : AuxStruct4 K h_step_5712) : φ (D p K I Q) = D p K (aux_sym_5895 p h I) (φ Q) := by
  classical
  rw [aux_eq_lem_4613 (aux_sym_5895 p h I), aux_lem_20335 hφ Q (Finset.subset_insert I _), coeff_sum,
    Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _), coeff_monomial, ite_eq_left rfl]
  intro J _ aux_sym_5952
  rw [coeff_monomial, ite_eq_right ((aux_injective_lem_221 h).ne aux_sym_5952)]

theorem aux_mem_lem_2587 [CharP K p] (hφ : ∀ v, φ (X v) = X (aux_sym_362 h v) ^ p ^ (dep v.1.1 - h_step_5712 v.1.1)) {c : ℝ}
    {Q R : AuxStruct4 K h_step_5712} (hR : R ∈ aux_sym_7393 p c Q) : φ R ∈ aux_sym_7393 p c (φ Q) := by
  have hle : aux_sym_7393 p c Q ≤ (aux_sym_7393 p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, aux_sym_150 hφ]
    exact aux_sym_6734 (by rwa [aux_eq_lem_14468]) _
  exact hle hR

theorem aux_eq_lem_5312 [Finite ι] (hφ : ∀ v, φ (X v) = X (aux_sym_362 h v) ^ p ^ (dep v.1.1 - h_step_5712 v.1.1))
    {R : AuxStruct4 K dep} {γ : ℝ} (hγ : R ∈ submoduleDef_85 p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : aux_sym_384 dep, h_step_5712 w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : aux_sym_384 dep, p ^ (dep w.1.1 - h_step_5712 w.1.1) ∣ b w) :
    ∃ Q ∈ submoduleDef_85 p h_step_5712 K 1 γ, φ Q = R := by
  obtain ⟨Q, hQ, hs⟩ := aux_lem_25906 hφ (R := R) fun b hb =>
    aux_lem_18408 (aux_injective_lem_362 h)
      (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩)) fun v => hd b hb (aux_sym_362 h v)
  refine ⟨Q, aux_iff_lem_956.2 fun a ha => ?_, hQ⟩
  rw [← aux_eq_lem_14468 h]
  exact aux_iff_lem_956.1 hγ _ (hs a ha)

end aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_9444
