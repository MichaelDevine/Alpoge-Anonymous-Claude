module
public import Proofs.WittVector.WittMvpolyMatrix12

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2143
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs243

namespace WittMvpolyNs3
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

def auxDef_7583 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : AuxNs536 K n ι :=
  (aux_sym_3790 p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def wittRingHomPrimeDef_3 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_37 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittRingHomPrimeDef_3 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem aux_mem_lem_26 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : AuxNs536 K n ι} (h : A ∈ submoduleDef_45 p _ K ω x) (hxy : x ≤ y) :
    A ∈ submoduleDef_45 p _ K ω y := aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hxy

def aux_decl_417 {ι : Type} (hn : 0 < n) (l : ι) : aux_sym_384 fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem coeff_eq_lem_96 {ι : Type} (hn : 0 < n) (l : ι) :
    (aux_sym_3790 p (fun _ : ι => n) K l).coeff 0 = (X (aux_decl_417 hn l) : AuxNs536 K n ι) := dif_pos hn

theorem coeff_eq_lem_133 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : aux_sym_3628 p ι S) (l : ι) :
    ev K _ x ((aux_sym_3790 p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [coeff_eq_lem_96 hn, aux_lem_23598]
  rfl

theorem aux_eq_lem_2330 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : aux_sym_3628 p ι S) (l : ι) :
    ev K _ x (auxDef_7583 p K n l) = wittRingHomPrimeDef_3 p n S (x l) := by
  rw [auxDef_7583, map_pow, coeff_eq_lem_133 hn, coeff_eq_of_witt_lem_37]

theorem aux_mem_lem_1315 {ι : Type} (hn : 0 < n) (l : ι) : auxDef_7583 p K n l ∈ submoduleDef_45 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [auxDef_7583, coeff_eq_lem_96 hn, X_pow_eq_monomial]
  refine aux_sym_6919.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), aux_sym_377, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [aux_sym_3308, aux_decl_417, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

theorem prod_mem_lem {ι α : Type} (s : Finset α) (A : α → AuxNs536 K n ι) (d : α → ℝ) (h : ∀ a ∈ s, A a ∈ submoduleDef_45 p _ K 1 (d a)) :
    ∏ a ∈ s, A a ∈ submoduleDef_45 p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact aux_sym_3570 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem aeval_mem_of_mvpoly_lem_9 {ι : Type} (hn : 0 < n) {F : MvPolynomial ι ℤ} {c : ℕ} (hF : F.totalDegree ≤ c) :
    aeval (auxDef_7583 p K n) F ∈ submoduleDef_45 p (fun _ : ι => n) K 1 c := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine zsmul_mem (aux_mem_lem_26 (prod_mem_lem _ _ (fun l => (a l : ℝ) * 1) fun l _ => aux_mem_lem_1507 (aux_mem_lem_1315 hn l) _) ?_) _
  have := (le_totalDegree ha).trans hF
  simp only [mul_one]
  exact_mod_cast this

theorem aeval_of_mvpoly_lem_11 {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : ι → A) (F : MvPolynomial ι ℤ) :
    f (aeval x F) = aeval (fun l => f (x l)) F := by
  have : f.comp (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom = (aeval fun l => f (x l) : MvPolynomial ι ℤ →ₐ[ℤ] B).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp
  exact DFunLike.congr_fun this F

theorem aeval_eq_of_witt_mvpoly_lem_4 {ι S : Type} [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : ι → WittVector p S) (F : MvPolynomial ι ℤ) :
    wittMvpolyRingHomDef p (aux_sym_1256.aux_sym_7932 p) x (up p F) = aeval x F := by
  have : (wittMvpolyRingHomDef p (aux_sym_1256.aux_sym_7932 p) x).comp (MvPolynomial.map (Int.castRingHom _)) =
      (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp [wittMvpolyRingHomDef]
  exact DFunLike.congr_fun this F

theorem eq_of_mvpoly_lem_249 {α β S : Type} [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] [CharP S p] (hn : 0 < n) (x : aux_sym_3628 p (α ⊕ β) S)
    (F : MvPolynomial α ℤ) :
    ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_5221 p (aux_sym_1256.aux_sym_7932 p) n (β := β) (up p F)) = wittRingHomPrimeDef_3 p n S (aeval (x ∘ .inl) F) := by
  rw [aux_sym_5221, aeval_eq_of_witt_mvpoly_lem_4, map_pow, coeff_eq_of_witt_lem_37]
  congr 1
  have h₁ := aeval_of_mvpoly_lem_11 ((ev (aux_sym_1256.aux_sym_7932 p) (fun _ : α ⊕ β => n) x).toRingHom.comp WittVector.constantCoeff)
    (fun a => aux_sym_3790 p (fun _ : α ⊕ β => n) (aux_sym_1256.aux_sym_7932 p) (.inl a)) F
  have h₂ := aeval_of_mvpoly_lem_11 (WittVector.constantCoeff (p := p) (R := S)) (x ∘ .inl) F
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  congr 2
  funext a
  exact coeff_eq_lem_133 hn x _

theorem aux_sym_6621 {ι : Type} {A : AuxNs536 K n ι} {c : ℝ} (t₀ : ℝ) (h : A ∈ submoduleDef_85 p _ K 1 c) :
    A ∈ submoduleDef_45 p _ K (fun _ => t₀) (t₀ * c) := by
  refine aux_sym_6919.2 fun a ha => le_of_eq ?_
  rw [← aux_iff_lem_956.1 h a ha]
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

variable {σ ν ζ φ : Type}

def aux_sym_7033 (σ ν : Type) (f : Option φ) : Option ζ → aux_sym_311 σ ν φ ⊕ aux_sym_2032 ζ φ :=
  fun o => o.elim (.inl (.inr (.inl f))) fun w => .inr (.inl (f, w))

theorem aux_injective_lem_285 (f : Option φ) : Function.Injective (aux_sym_7033 σ ν (ζ := ζ) f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [aux_sym_7033]

def mvpolyOptionProdDef [Fintype φ] (k : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) : MvPolynomial (aux_sym_311 σ ν φ) ℤ :=
  rename .inl (hom k D) * (aux_sym_5 bi σ none *
    (X (.inl none) * (∏ f : φ, X (.inr (.inl (some f)))) * ∏ f : φ, X (.inr (.inr (f, 0)))))

theorem eq_of_mvpoly_option_lem_4 [Fintype φ] (k : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) :
    mvpolyDef_332 k D bi = mvpolyOptionProdDef k D bi * X (.inr (.inl none)) := by
  rw [mvpolyDef_332, mvpolyOptionProdDef, aux_sym_176, Fintype.prod_option]
  ring

theorem mvpoly_card_le_of_option_lem [Fintype φ] {k : ℕ} {D : MvPolynomial (σ ⊕ ν) ℤ} (bi : Option φ → ν) (h : (hom k D).totalDegree ≤ k) :
    (mvpolyOptionProdDef k D bi).totalDegree ≤ k + 2 + 2 * Fintype.card φ := by
  have prod : ∀ g : φ → aux_sym_311 σ ν φ, (∏ f : φ, (X (g f) : MvPolynomial (aux_sym_311 σ ν φ) ℤ)).totalDegree ≤ Fintype.card φ :=
    fun g => (totalDegree_finset_prod _ _).trans (by simp)
  have h₀ := (totalDegree_rename_le (Sum.inl : _ → aux_sym_311 σ ν φ) (hom k D)).trans h
  have h₁ := prod fun f => .inr (.inl (some f))
  have h₂ := prod fun f => .inr (.inr (f, 0))
  refine (totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add h₀ ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X _).le
    ((totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X _).le h₁)) h₂))))).trans (by omega)

theorem aux_sym_296 [Fintype φ] [DecidableEq φ] (hH : mvpolyCoeffOptionDef_2) {k a : ℕ} {D : MvPolynomial (σ ⊕ ν) ℤ}
    {b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ} {bi : Option φ → ν} (hD : D.totalDegree ≤ k)
    (hb : ∀ f w, (b f w).totalDegree ≤ k) {S : Type} [Field S] [CharP S p] (x : aux_sym_3628 p (aux_sym_311 σ ν φ ⊕ aux_sym_2032 ζ φ) S)
    (h0 : (aeval (x ∘ .inl) (mvpolyDef_332 k D bi)).coeff 0 ≠ 0)
    (hr : ∀ l, aeval (x ∘ .inl) (mvpolyDef_332 k D bi) * x (.inr l) = aeval (x ∘ .inl) (auxDef_11515 k a D b bi l)) :
    ∃ (t : aux_sym_3628 p (σ ⊕ ν) S) (y : Option φ → aux_sym_3628 p ζ S), (x (.inl (.inl none))).coeff 0 ≠ 0 ∧
      (x (.inl (.inl (some (.inr (bi none)))))).coeff 0 ≠ 0 ∧ (∀ f, (x (.inl (.inr (.inl f)))).coeff 0 ≠ 0) ∧
      (aeval t D).coeff 0 ≠ 0 ∧ (∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l) ∧
      (∀ f w, x (.inr (.inl (f, w))) = x (.inl (.inr (.inl f))) * y f w ∧ aeval t D * y f w = aeval t (b f w)) ∧
      ∀ f, x (.inr (.inr (f, 0))) * x (.inl (.inr (.inr (f, 0)))) * x (.inl (.inl (some (.inr (bi none))))) =
          x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inl (some (.inr (bi (some f)))))) * x (.inl (.inr (.inl none))) ^ a ∧
        x (.inr (.inr (f, 1))) * x (.inl (.inr (.inr (f, 0)))) =
          1 - x (.inl (.inr (.inr (f, 2)))) * x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inr (.inl (some f)))) ^ a := by
  have ne : ∀ {y : WittVector p S}, y.coeff 0 ≠ 0 → y ≠ 0 := fun h e => h (by rw [e, WittVector.zero_coeff])
  have left : ∀ {y z : WittVector p S}, (y * z).coeff 0 ≠ 0 → y.coeff 0 ≠ 0 := fun h =>
    left_ne_zero_of_mul (by rwa [WittVector.mul_coeff_zero] at h)
  have right : ∀ {y z : WittVector p S}, (y * z).coeff 0 ≠ 0 → z.coeff 0 ≠ 0 := fun h =>
    right_ne_zero_of_mul (by rwa [WittVector.mul_coeff_zero] at h)
  have split : ∀ f, aeval (x ∘ .inl) (aux_sym_176 σ ν (Finset.univ : Finset φ)) =
      aeval (x ∘ .inl) (aux_sym_176 σ ν (Finset.univ.erase f)) * x (.inl (.inr (.inr (f, 0)))) := fun f => by
    rw [aux_sym_176, aux_sym_176, ← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    simp only [map_mul, aeval_X, Function.comp]
    ring
  simp only [mvpolyDef_332, map_mul, aeval_rename, aux_sym_5, aeval_X] at h0 hr
  have hm := right (right h0)
  have hm' := hm
  rw [aux_sym_176, map_mul, map_mul, aeval_X] at hm'
  have hN := left (left hm')
  have hβ := left (right h0)
  have hn : ∀ f, (x (.inl (.inr (.inl f)))).coeff 0 ≠ 0 := fun f => by
    have := right (left hm')
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f), map_mul, aeval_X] at this
    exact left this
  obtain ⟨N', hN'⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hN).exists_right_inv
  choose n' hn' using fun f => (WittVector.isUnit_of_coeff_zero_ne_zero _ (hn f)).exists_right_inv
  simp only [Function.comp] at hN' hN hβ
  have ht : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * (N' * x (.inl (.inl (some l)))) := fun l => by
    rw [← mul_assoc, hN', one_mul]
  have hom' : ∀ F : MvPolynomial (σ ⊕ ν) ℤ, F.totalDegree ≤ k → aeval ((x ∘ .inl) ∘ .inl) (hom k F) =
      x (.inl (.inl none)) ^ k * aeval (fun l => N' * x (.inl (.inl (some l)))) F :=
    fun F hF => ((hH _ k).1 F hF).2.2 _ _ _ ht
  have h_step_39816 := left h0
  refine ⟨fun l => N' * x (.inl (.inl (some l))), fun f w => n' f * x (.inr (.inl (f, w))), hN, hβ, hn,
    right (hom' D hD ▸ h_step_39816), ht, fun f w => ⟨by rw [← mul_assoc, hn', one_mul], ?_⟩, fun f => ⟨?_, ?_⟩⟩
  · have h := hr (.inl (f, w))
    simp only [auxDef_11515, map_mul, aeval_rename, aux_sym_5, aeval_X, hom' D hD, hom' _ (hb f w), Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k (ne hN)) (mul_ne_zero (ne hβ) (ne hm))) ?_
    simp only [Function.comp]
    linear_combination n' f * h + x (.inl (.inl none)) ^ k * aeval (fun l => N' * x (.inl (.inl (some l)))) (b f w) *
      x (.inl (.inl (some (.inr (bi none))))) * aeval (x ∘ .inl) (aux_sym_176 σ ν (Finset.univ : Finset φ)) * hn' f
  · have h := hr (.inr (f, 0))
    simp only [auxDef_11515, map_mul, map_pow, aeval_rename, aux_sym_5, aeval_X, if_true, split f, Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (ne h_step_39816) (ne (left (split f ▸ hm)))) ?_
    linear_combination h
  · have h := hr (.inr (f, 1))
    simp only [auxDef_11515, map_mul, map_pow, map_sub, map_one, aeval_rename, aux_sym_5, aeval_X, one_ne_zero, if_false, split f,
      Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (ne h_step_39816) (ne (left (split f ▸ hm)))) (ne hβ)) ?_
    linear_combination h

def bound (c n k : ℕ) : ℕ := n * k * (k + 3 + 2 * c) + 2

theorem card_option_eq_of_mvpoly_lem (hT : AuxNs210) (hH : mvpolyCoeffOptionDef_2) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] {k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (Q₀ : AuxNs536 (aux_sym_1256.aux_sym_7932 p) n σ) (R : Option φ → AuxNs536 (aux_sym_1256.aux_sym_7932 p) n ζ) (hD : D.totalDegree ≤ k)
    (hb : ∀ f w, (b f w).totalDegree ≤ k) (hQ : Q₀ ≠ 0) (h_step_17065 : Q₀ ∈ submoduleDef_45 p _ _ 1 k)
    (hR : ∀ f, R f ∈ submoduleDef_45 p _ _ 1 k ∧ mvpolyPrimeCoeffDef p n D (b f) (bi f) Q₀ (R f)) :
    ∃ P, AuxStruct25 p (aux_sym_1256.aux_sym_7932 p) n (up p (mvpolyDef_332 k D bi)) (fun l => up p (auxDef_11515 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) (bound (Fintype.card φ) n k) P ∧
      ∀ (τ : aux_sym_311 σ ν φ ⊕ aux_sym_2032 ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ submoduleDef_45 p _ _ τ (t₀ * (n * k : ℕ)) := by
  obtain ⟨-, -, -, h_step_19381, aux_sym_8661⟩ := hT p (aux_sym_1256.aux_sym_7932 p) n
  choose R' h_step_44596 _ hR' using fun f => aux_sym_8661 k (R f) hn (hR f).1
  obtain ⟨Q', h_step_21835, h_step_54612, hQ'⟩ := aux_sym_8661 k Q₀ hn h_step_17065
  obtain ⟨a, ha⟩ : ∃ a, n * k = a + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hn hk).ne'
  have aux_sym_10658 := fun f : Option φ => h_step_19381 (aux_sym_7033 σ ν (ζ := ζ) f) (aux_injective_lem_285 f)
  have inj : Function.Injective fun s : Option σ => (.inl (.inl (s.map .inl)) : aux_sym_311 σ ν φ ⊕ aux_sym_2032 ζ φ) := by
    rintro (_ | s) (_ | s') h <;> simp_all
  have h_step_5104 : ∀ f, pull p _ n (aux_sym_7033 σ ν f) (R' f) ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (n * k : ℕ) := fun f =>
    (aux_sym_10658 f).1 1 _ _ (aux_sym_6919.2 fun c hc => (aux_iff_lem_956.1 (h_step_44596 f) c hc).le)
  have aux_sym_7269 : n * k + 2 ≤ bound (Fintype.card φ) n k := by
    rw [bound]
    nlinarith [Nat.zero_le (n * k * (k + 2 + 2 * Fintype.card φ))]
  have val : ∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] [CharP S p] (x : aux_sym_3628 p (aux_sym_311 σ ν φ ⊕ aux_sym_2032 ζ φ) S),
      (wittMvpolyRingHomDef p (aux_sym_1256.aux_sym_7932 p) (x ∘ .inl) (up p (mvpolyDef_332 k D bi))).coeff 0 ≠ 0 →
      (∀ l, wittMvpolyRingHomDef p (aux_sym_1256.aux_sym_7932 p) (x ∘ .inl) (up p (mvpolyDef_332 k D bi)) * x (.inr l) =
        wittMvpolyRingHomDef p (aux_sym_1256.aux_sym_7932 p) (x ∘ .inl) (up p (auxDef_11515 k (n * k) D b bi l))) →
      ∃ (q : S) (r : Option φ → S), wittRingHomPrimeDef_3 p n S (x (.inl (.inl (some (.inr (bi none)))))) ≠ 0 ∧
        ev _ _ x (pull p _ n (fun s : Option σ => .inl (.inl (s.map .inl))) Q') =
          wittRingHomPrimeDef_3 p n S (x (.inl (.inl none))) ^ (n * k) * q ∧
        (∀ f, ev _ _ x (pull p _ n (aux_sym_7033 σ ν f) (R' f)) = wittRingHomPrimeDef_3 p n S (x (.inl (.inr (.inl f)))) ^ (n * k) * r f ∧
          wittRingHomPrimeDef_3 p n S (x (.inl (.inl none))) * q = wittRingHomPrimeDef_3 p n S (x (.inl (.inl (some (.inr (bi f)))))) * r f) ∧
        ∀ f, x (.inr (.inr (f, 0))) * x (.inl (.inr (.inr (f, 0)))) * x (.inl (.inl (some (.inr (bi none))))) =
            x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inl (some (.inr (bi (some f)))))) *
              x (.inl (.inr (.inl none))) ^ (n * k) ∧
          x (.inr (.inr (f, 1))) * x (.inl (.inr (.inr (f, 0)))) = 1 - x (.inl (.inr (.inr (f, 2)))) *
            x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inr (.inl (some f)))) ^ (n * k) := by
    intro S _ _ _ x h0 hr
    simp only [aeval_eq_of_witt_mvpoly_lem_4] at h0 hr
    obtain ⟨t, y, hN, hβ, hn', h_step_21322, ht, hy, aux_sym_8385⟩ := aux_sym_296 hH hD hb x h0 hr
    refine ⟨ev _ _ (fun l => t (.inl l)) Q₀, fun f => ev _ _ (y f) (R f), pow_ne_zero _ hβ, ?_, fun f => ⟨?_, ?_⟩, aux_sym_8385⟩
    · rw [(h_step_19381 _ inj).2.2.1]
      exact hQ' S _ _ hN fun w => ht (.inl w)
    · rw [(aux_sym_10658 f).2.2.1]
      exact hR' f S _ _ (hn' f) fun w => (hy f w).1
    · rw [(hR f).2 S t (y f) (Ne.isUnit h_step_21322) fun w j _ => congrArg (·.coeff j) (hy f w).2, ht, map_mul, mul_assoc]
      rfl
  refine ⟨pull p _ n (aux_sym_7033 σ ν none) (R' none), ⟨aux_mem_lem_26 (h_step_5104 none) (Nat.cast_le.2 (by omega)), fun f => ?_, ?_⟩,
    fun τ t₀ h₁ h₂ => (aux_sym_10658 none).1 τ _ _ ?_⟩
  · refine ⟨auxDef_7583 p _ n (.inl (.inr (.inr (f, 2)))) * auxDef_7583 p _ n (.inr (.inr (f, 0))) *
      pull p _ n (aux_sym_7033 σ ν (some f)) (R' (some f)) +
        auxDef_7583 p _ n (.inr (.inr (f, 1))) * pull p _ n (aux_sym_7033 σ ν none) (R' none), ?_, ?_⟩
    · have aux_sym_8585 : ((n * k : ℕ) : ℝ) + 2 ≤ bound (Fintype.card φ) n k := by exact_mod_cast aux_sym_7269
      exact add_mem (aux_mem_lem_26 (aux_sym_3570 (aux_sym_3570 (aux_mem_lem_1315 hn _) (aux_mem_lem_1315         hn _)) (h_step_5104 _)) (by linarith))
        (aux_mem_lem_26 (aux_sym_3570 (aux_mem_lem_1315 hn _) (h_step_5104 _)) (by linarith))
    · intro S _ _ x h0 hr
      have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
      obtain ⟨q, r, hβ, -, hr', aux_sym_8385⟩ := val S x h0 hr
      have hA := congrArg (wittRingHomPrimeDef_3 p n S) (aux_sym_8385 f).1
      have hμ := congrArg (wittRingHomPrimeDef_3 p n S) (aux_sym_8385 f).2
      simp only [map_mul, map_pow, map_sub, map_one] at hA hμ
      have hu : ev _ _ x (coeffDef_24 p (aux_sym_1256.aux_sym_7932 p) n (β := aux_sym_2032 ζ φ) (.inr (.inr (f, 0)) : aux_sym_311 σ ν φ)) = _ :=
        aux_eq_lem_2330 hn x (.inl (.inr (.inr (f, 0))))
      simp only [map_mul, map_sub, map_add, aux_eq_lem_2330 hn, hu, (hr' none).1, (hr' (some f)).1]
      refine mul_left_cancel₀ hβ ?_
      linear_combination (-(wittRingHomPrimeDef_3 p n S (x (.inl (.inr (.inr (f, 2))))) *
          wittRingHomPrimeDef_3 p n S (x (.inl (.inr (.inl (some f))))) ^ (n * k) * r (some f))) * hA -
        (wittRingHomPrimeDef_3 p n S (x (.inl (.inl (some (.inr (bi none)))))) * wittRingHomPrimeDef_3 p n S (x (.inl (.inr (.inl none)))) ^ (n * k) *
          r none) * hμ +
        (wittRingHomPrimeDef_3 p n S (x (.inl (.inr (.inr (f, 2))))) * wittRingHomPrimeDef_3 p n S (x (.inl (.inr (.inr (f, 1))))) *
          wittRingHomPrimeDef_3 p n S (x (.inl (.inr (.inl (some f))))) ^ (n * k) *
          wittRingHomPrimeDef_3 p n S (x (.inl (.inr (.inl none)))) ^ (n * k)) * ((hr' (some f)).2 - (hr' none).2)
  · refine ⟨Q', (n * k : ℕ), aeval (auxDef_7583 p _ n) (mvpolyOptionProdDef k D bi) ^ (n * k) * auxDef_7583 p _ n (.inl none) ^ a *
      auxDef_7583 p _ n (.inl (some (.inr (bi none)))), n * k, by omega, h_step_54612 hQ, h_step_21835, Nat.cast_le.2 (by omega), ?_, ?_⟩
    · refine aux_mem_lem_26 (aux_sym_3570 (aux_sym_3570 (aux_mem_lem_1507 (aeval_mem_of_mvpoly_lem_9 hn (mvpoly_card_le_of_option_lem bi ((hH _ k).1 D hD).1)) _)
        (aux_mem_lem_1507 (aux_mem_lem_1315 hn _) _)) (aux_mem_lem_1315 hn _)) ?_
      have : n * k * (k + 2 + 2 * Fintype.card φ) + a * 1 + 1 ≤ bound (Fintype.card φ) n k := by
        rw [bound]
        nlinarith
      exact_mod_cast this
    · intro S _ _ x h0 hr
      have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
      obtain ⟨q, r, -, hq, hr', -⟩ := val S x h0 hr
      have hc : ev (aux_sym_1256.aux_sym_7932 p) _ (x ∘ .inl) (aeval (auxDef_7583 p (aux_sym_1256.aux_sym_7932 p) n) (mvpolyOptionProdDef k D bi)) =
          wittRingHomPrimeDef_3 p n S (aeval (x ∘ .inl) (mvpolyOptionProdDef k D bi)) := by
        rw [aeval_of_mvpoly_lem_11 (wittRingHomPrimeDef_3 p n S)]
        refine (aeval_of_mvpoly_lem_11 (ev (aux_sym_1256.aux_sym_7932 p) _ (x ∘ .inl)).toRingHom _ _).trans ?_
        congr 2
        funext l
        exact aux_eq_lem_2330 hn _ l
      rw [map_sub, map_mul, map_mul, map_pow, eq_of_mvpoly_lem_249 hn, hq, (hr' none).1, (h_step_19381 _ Sum.inl_injective).2.2.1, map_mul,
        map_mul, map_pow, map_pow, hc, aux_eq_lem_2330 hn, aux_eq_lem_2330 hn, eq_of_mvpoly_option_lem_4, map_mul, map_mul, aeval_X, mul_pow, ha]
      simp only [Function.comp]
      linear_combination (wittRingHomPrimeDef_3 p n S (aeval (x ∘ .inl) (mvpolyOptionProdDef k D bi)) ^ (a + 1) *
        wittRingHomPrimeDef_3 p n S (x (.inl (.inr (.inl none)))) ^ (a + 1) * wittRingHomPrimeDef_3 p n S (x (.inl (.inl none))) ^ a) * (hr' none).2
  · have : τ ∘ aux_sym_7033 σ ν none = fun _ => t₀ := by
      funext o
      cases o with
      | none => exact h₁
      | some w => exact h₂ w
    rw [this]
    exact aux_sym_6621 t₀ (h_step_44596 none)

end WittMvpolyNs3

theorem aux_lem_15175 : mvpolyPrimeOptionDef := fun hT hH _ _ _ φ _ _ _ _ _ n k hn hk =>
  ⟨WittMvpolyNs3.bound (Fintype.card φ) n k, fun _ _ D b bi Q₀ R => WittMvpolyNs3.card_option_eq_of_mvpoly_lem hT hH hn hk D b bi Q₀ R⟩

end aux_sym_5167.aux_sym_10678.AuxNs2143
