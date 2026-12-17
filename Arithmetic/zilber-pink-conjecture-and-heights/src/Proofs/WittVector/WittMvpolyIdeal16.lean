module
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe10
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq15

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_9444
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep h_step_5712 : ι → ℕ} {K : Type} [Field K]

def aux_sym_362 (h : ∀ l, h_step_5712 l ≤ dep l) (v : aux_sym_384 h_step_5712) : aux_sym_384 dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩

theorem aux_injective_lem_362 (h : ∀ l, h_step_5712 l ≤ dep l) : Function.Injective (aux_sym_362 h) :=
  fun _ _ huv => Subtype.ext (Subtype.mk.inj huv)

variable (p) in
def aux_sym_5895 (h : ∀ l, h_step_5712 l ≤ dep l) : aux_sym_87 h_step_5712 →+ aux_sym_87 dep :=
  up (aux_sym_362 h) fun v => p ^ (dep v.1.1 - h_step_5712 v.1.1)

theorem aux_injective_lem_221 (h : ∀ l, h_step_5712 l ≤ dep l) : Function.Injective (aux_sym_5895 p h) :=
  aux_injective_lem_230 (aux_injective_lem_362 h) fun _ => (pow_pos (Fact.out : p.Prime).pos _).ne'

theorem aux_eq_lem_14468 (h : ∀ l, h_step_5712 l ≤ dep l) (a : aux_sym_87 h_step_5712) : aux_sym_377 p 1 (aux_sym_5895 p h a) = aux_sym_377 p 1 a := by
  refine finsupp_eq_lem_128 (fun ⟨⟨l, j⟩, hj⟩ => ?_) a
  have e : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - h_step_5712 l) * (p : ℝ) ^ h_step_5712 l := by
    rw [← pow_add, Nat.sub_add_cancel (h l)]
  simp only [aux_sym_362, aux_sym_3308, Pi.one_apply, one_mul, Nat.cast_pow]
  rw [e, mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero))]

def aux_decl_417 (h0 : ∀ l, 1 ≤ dep l) (l : ι) : aux_sym_384 dep := ⟨(l, 0), h0 l⟩

theorem finsupp_lem_33 (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    aux_sym_377 p 1 (up (aux_decl_417 h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  rw [aux_sym_377, finsupp_eq_lem_128 (w := fun _ : ι => (1 : ℝ)) fun l => ?_]
  · rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
    simp
  · simp only [aux_decl_417, aux_sym_3308, Pi.one_apply, one_mul, Nat.cast_pow, zero_add, pow_one]
    rw [mul_div_assoc', ← pow_succ, Nat.sub_add_cancel (h0 l),
      div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]

omit [Fact p.Prime] in
theorem sum_le_lem_215 [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l)
    {S : ℕ} (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧
      (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  have hle : Function.update dep l (dep l - 1) ≤ dep :=
    update_le_iff.2 ⟨Nat.sub_le _ _, fun _ _ => le_rfl⟩
  refine ⟨hle, (le_update_iff (x := fun _ => 1)).2 ⟨by omega, fun j _ => h0 j⟩, ?_⟩
  have hlt : ∑ k, (Function.update dep l (dep l - 1) k - 1) < ∑ k, (dep k - 1) := by
    refine Finset.sum_lt_sum (fun k _ => Nat.sub_le_sub_right (hle k) 1) ⟨l, Finset.mem_univ _, ?_⟩
    rw [Function.update_self]; omega
  omega

theorem aux_eq_lem_6676 {S : Type} [CommRing S] (i : ι → ℕ) (x y : aux_sym_3628 p ι S) :
    aux_sym_3628.aux_decl_111 i (x + y) = aux_sym_3628.aux_decl_111 i x + aux_sym_3628.aux_decl_111 i y := by
  funext l
  change (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (x l + y l) = _
  rw [iterate_map_add]; rfl

omit [Fact p.Prime] in
theorem coeff_lem_88 {A : Type} [CommRing A] (v : aux_sym_384 dep) :
    (aux_sym_3790 p dep A v.1.1).coeff v.1.2 = X v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  simp [aux_sym_3790, hj]

variable {h : ∀ l, h_step_5712 l ≤ dep l} {φ : AuxStruct4 K h_step_5712 →ₐ[K] AuxStruct4 K dep}

theorem aux_lem_7174 (hφ : ∀ v, φ (X v) = X (aux_sym_362 h v) ^ p ^ (dep v.1.1 - h_step_5712 v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : aux_sym_3628 p ι S) (Q : AuxStruct4 K h_step_5712) :
    ev K dep z (φ Q) = ev K h_step_5712 (aux_sym_3628.aux_decl_111 (fun l => dep l - h_step_5712 l) z) Q := by
  suffices H : (ev K dep z).comp φ = ev K h_step_5712 (aux_sym_3628.aux_decl_111 (fun l => dep l - h_step_5712 l) z) from
    DFunLike.congr_fun H Q
  refine algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, hφ, map_pow, aux_lem_23598, aux_sym_3628.aux_decl_111, WittVector.iterate_frobenius_coeff]
  rfl

theorem ring_hom_eq_lem_69 (R : AuxStruct4 K dep) :
    ev K dep (aux_sym_3628.map (C : AuxStruct4 K dep →+* AuxStruct4 (AuxStruct4 K dep) dep) (aux_sym_3790 p dep K)) R = C R :=
  calc _ = IsScalarTower.toAlgHom K (AuxStruct4 K dep) (AuxStruct4 (AuxStruct4 K dep) dep) (ev K dep (aux_sym_3790 p dep K) R) :=
        (aux_eq_lem_16167 _ _ R).symm
    _ = C R := by rw [aux_eq_lem_5603]; rfl

theorem aux_lem_20335 [CharP K p] (hφ : ∀ v, φ (X v) = X (aux_sym_362 h v) ^ p ^ (dep v.1.1 - h_step_5712 v.1.1))
    (Q : AuxStruct4 K h_step_5712) {s : Finset (aux_sym_87 h_step_5712)} (hs : (aux_sym_1175 p h_step_5712 K Q).support ⊆ s) :
    aux_sym_1175 p dep K (φ Q) = ∑ I ∈ s, monomial (aux_sym_5895 p h I) (φ (D p K I Q)) := by
  have hu : ∀ v : aux_sym_384 h_step_5712, ev K h_step_5712 (aux_sym_3628.aux_decl_111 (fun l => dep l - h_step_5712 l) (aux_sym_3790 p dep (AuxStruct4 K dep)))
      (X v) = X (aux_sym_362 h v) ^ p ^ (dep v.1.1 - h_step_5712 v.1.1) := fun v => by
    rw [aux_lem_23598, aux_sym_3628.aux_decl_111, WittVector.iterate_frobenius_coeff,
      ← coeff_lem_88 (p := p) (A := AuxStruct4 K dep) (aux_sym_362 h v)]
    rfl
  rw [aux_sym_1175, aux_lem_7174 hφ, aux_eq_lem_6676, aux_decl_174 _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [eq_of_mvpoly_alg_hom_lem_8 hu, ← aux_lem_7174 hφ, ring_hom_eq_lem_69, C_mul_monomial, mul_one]; rfl

theorem aux_sym_150 [CharP K p] (hφ : ∀ v, φ (X v) = X (aux_sym_362 h v) ^ p ^ (dep v.1.1 - h_step_5712 v.1.1))
    (I : aux_sym_87 h_step_5712) (Q : AuxStruct4 K h_step_5712) : φ (D p K I Q) = D p K (aux_sym_5895 p h I) (φ Q) := by
  classical
  rw [aux_eq_lem_4613 (aux_sym_5895 p h I), aux_lem_20335 hφ Q (Finset.subset_insert I _), coeff_sum]
  simp only [coeff_monomial, (aux_injective_lem_221 h).eq_iff, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_insert_self, if_true]

theorem aux_mem_lem_2587 [CharP K p] (hφ : ∀ v, φ (X v) = X (aux_sym_362 h v) ^ p ^ (dep v.1.1 - h_step_5712 v.1.1))
    {c : ℝ} {Q R : AuxStruct4 K h_step_5712} (hR : R ∈ aux_sym_7393 p c Q) : φ R ∈ aux_sym_7393 p c (φ Q) := by
  have key : aux_sym_7393 p c Q ≤ (aux_sym_7393 p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, aux_sym_150 hφ]
    exact aux_sym_6734 ((aux_eq_lem_14468 h I).trans_le hI) _
  exact key hR

theorem aux_eq_lem_5312 [Finite ι] (hφ : ∀ v, φ (X v) = X (aux_sym_362 h v) ^ p ^ (dep v.1.1 - h_step_5712 v.1.1))
    {R : AuxStruct4 K dep} {γ : ℝ} (hγ : R ∈ submoduleDef_85 p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : aux_sym_384 dep, h_step_5712 w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : aux_sym_384 dep, p ^ (dep w.1.1 - h_step_5712 w.1.1) ∣ b w) :
    ∃ Q ∈ submoduleDef_85 p h_step_5712 K 1 γ, φ Q = R := by
  have hpre : ∀ b ∈ R.support,
      ∃ a, up (aux_sym_362 h) (fun v : aux_sym_384 h_step_5712 => p ^ (dep v.1.1 - h_step_5712 v.1.1)) a = b := fun b hb =>
    aux_lem_18408 (aux_injective_lem_362 h) (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩))
      fun v => hd b hb (aux_sym_362 h v)
  obtain ⟨Q, hQ, hs⟩ := aux_lem_25906 hφ hpre
  exact ⟨Q, aux_iff_lem_956.2 fun a ha => (aux_eq_lem_14468 h a).symm.trans (aux_iff_lem_956.1 hγ _ (hs a ha)), hQ⟩

end aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_9444
