module
public import Proofs.General.AuxLemmas67
public import Proofs.WittVector.WittMvpolyAlgHom5

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
namespace AuxNs4370
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core

theorem mvpoly_aeval_eq_lem_55 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (aux_sym_3563 c (X : ι → MvPolynomial ι ℤ) F) = aux_sym_3563 c x F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [aux_sym_3563]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F v hF =>
    rw [map_mul, map_mul, map_mul, hF]
    rcases v with g | l <;> simp [aux_sym_3563]

theorem mem_of_mvpoly_prime_lem_3 (hG : mvpolyAevalDef_89) (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (hn : 0 < n)
    (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) fun _ : σ => n) (K : ℝ)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) Ω] [CharP Ω p]
      (x : aux_sym_3628 p (σ ⊕ ν) Ω), (aeval x D).coeff 0 ≠ 0 →
      ∃ R ∈ submoduleDef_45 p (fun _ : ζ => n) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 K, ∃ y : aux_sym_3628 p ζ Ω,
        (∀ w, aeval x D * y w = aeval x (b w)) ∧
        ev _ _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev _ _ y R) :
    ∃ R ∈ submoduleDef_45 p (fun _ : ζ => n) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 K, mvpolyPrimeCoeffDef p n D b i Q₀ R := by
  classical
  let A := AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) fun _ : σ ⊕ ν => n
  let Ω := AlgebraicClosure (FractionRing A)
  let j : A →ₐ[aux_sym_4249.aux_sym_1256.aux_sym_7932 p] Ω :=
    (IsScalarTower.toAlgHom (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (FractionRing A) Ω).comp
      (IsScalarTower.toAlgHom (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) A (FractionRing A))
  have hj : Function.Injective j := fun a b hab =>
    IsFractionRing.injective A (FractionRing A) ((algebraMap (FractionRing A) Ω).injective hab)
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) Ω).injective p
  by_cases hD : (aeval (aux_sym_3628.map j.toRingHom (aux_sym_3790 p _ (aux_sym_4249.aux_sym_1256.aux_sym_7932 p))) D).coeff 0 = 0
  · exact ⟨0, zero_mem _, hG p n D b i Q₀ 0 Ω j 0 hn hj (Or.inl hD)⟩
  · obtain ⟨R, hR, y, hy, hq⟩ := h Ω _ hD
    exact ⟨R, hR, hG p n D b i Q₀ R Ω j y hn hj (Or.inr ⟨hy, hq⟩)⟩


theorem aux_lem_13604 {p : ℕ} [Fact p.Prime] {K ι κ : Type} [CommRing K] {dep : ι → ℕ} {h_step_5712 : κ → ℕ} {S : Type}
    [CommRing S] [Algebra K S] (φ : κ → ι) (h : ∀ k, h_step_5712 k = dep (φ k)) (z : aux_sym_3628 p ι S) (Q : AuxStruct4 K h_step_5712) :
    ev K dep z (rename (AuxNs2270.aux_decl_674 φ h) Q) = ev K h_step_5712 (fun k => z (φ k)) Q := by
  rw [ev, ev, aeval_rename]
  rfl

abbrev aux_sym_264 (σ φ : Type) (M : Option φ → ℕ) : Type := (Σ f : Option φ, Fin (M f)) ⊕ (σ ⊕ Unit)

section Data
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ)

def auxDef_2379 : γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ) := .inr (.inr (.inr (.inl ())))

def prodDef_7 : MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ := ∏ f, D' f ^ (N f + 1)

def aux_decl_84 : MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ := X auxDef_2379 * prodDef_7 D' N

open Classical in
def aux_sym_1845 (f : Option φ) : aux_sym_264 σ φ M → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ :=
  Sum.elim (fun s => if s.1 = f then X auxDef_2379 * b' s.1 s.2 * D' s.1 * ∏ f' ∈ Finset.univ.erase s.1, D' f' ^ (N f' + 1) else 0)
    fun _ => 0

def aux_sym_6262 : aux_sym_264 σ φ M → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun l => aux_decl_84 D' N * X (.inr (.inl l))) fun _ => prodDef_7 D' N)

end Data

section AuxNs5246
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ) (c : γ → ℤ)

theorem prod_eq_lem_39 {S : Type} [CommRing S] (x : σ ⊕ aux_sym_4414 ν ζ φ δ → S) :
    aux_sym_3563 c x (aux_decl_84 D' N) = x (.inr (.inr (.inl ()))) * ∏ f, aux_sym_3563 c x (D' f) ^ (N f + 1) := by
  simp only [aux_decl_84, prodDef_7, auxDef_2379, aux_sym_3563, map_mul, map_prod, map_pow, eval₂Hom_X', Sum.elim_inr]

theorem coeff_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] [IsDomain Ω] (x : aux_sym_3628 p (σ ⊕ aux_sym_4414 ν ζ φ δ) Ω)
    (h : (aux_sym_3563 c x (aux_decl_84 D' N)).coeff 0 ≠ 0) :
    (x (.inr (.inr (.inl ())))).coeff 0 ≠ 0 ∧ ∀ f, (aux_sym_3563 c x (D' f)).coeff 0 ≠ 0 := by
  have key : ∀ a : WittVector p Ω, a.coeff 0 = WittVector.constantCoeff a := fun _ => rfl
  rw [prod_eq_lem_39, key, map_mul, map_prod] at h
  refine ⟨by rw [key]; exact left_ne_zero_of_mul h, fun f => ?_⟩
  have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) f (Finset.mem_univ f)
  rw [map_pow] at h2
  rw [key]
  exact ne_zero_pow (Nat.succ_ne_zero _) h2

theorem mem_of_prime_coeff_lem (hG : mvpolyAevalDef_89) {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n) (f : Option φ)
    (Q₀ : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) fun _ : σ => n) (K : ℝ)
    (hprime : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) Ω] [CharP Ω p]
      (x : aux_sym_3628 p (σ ⊕ aux_sym_4414 ν ζ φ δ) Ω) (r : aux_sym_3628 p (Fin (M f)) Ω),
      (aux_sym_3563 c x (D' f)).coeff 0 ≠ 0 → (∀ a, aux_sym_3563 c x (D' f) ^ N f * r a = aux_sym_3563 c x (b' f a)) →
      ∃ R' ∈ submoduleDef_45 p (fun _ : Fin (M f) => n) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 K,
        ev _ _ (fun l => x (.inl l)) Q₀ = (x (aux_sym_2944 f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R') :
    ∃ R ∈ submoduleDef_45 p (fun _ : aux_sym_264 σ φ M => n) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 K,
      mvpolyPrimeCoeffDef p n (aux_sym_3563 c X (aux_decl_84 D' N)) (fun w => aux_sym_3563 c X (aux_sym_1845 D' N M b' f w)) (.inr (.inr (f, .inr (.inr 1)))) Q₀ R := by
  classical
  refine mem_of_mvpoly_prime_lem_3 hG p n hn _ _ _ Q₀ K ?_
  intro Ω _ _ _ _ x hx
  rw [mvpoly_aeval_eq_lem_55] at hx
  obtain ⟨-, hd⟩ := coeff_ne_zero_of_prime_lem D' N c x hx
  have hu : ∀ g, IsUnit (aux_sym_3563 c x (D' g)) := fun g => WittVector.isUnit_of_coeff_zero_ne_zero _ (hd g)
  let r : ∀ g, Fin (M g) → WittVector p Ω := fun g a => Ring.inverse (aux_sym_3563 c x (D' g)) ^ N g * aux_sym_3563 c x (b' g a)
  have hr : ∀ g a, aux_sym_3563 c x (D' g) ^ N g * r g a = aux_sym_3563 c x (b' g a) := fun g a => by
    simp only [r]
    rw [← mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ (hu g), one_pow, one_mul]
  obtain ⟨R', hR', hq⟩ := hprime Ω x (r f) (hd f) (hr f)
  refine ⟨rename (AuxNs2270.aux_decl_674 (fun a : Fin (M f) => (Sum.inl ⟨f, a⟩ : aux_sym_264 σ φ M)) fun _ => rfl) R',
    AuxNs2270.aux_mem_lem_1915 (φ := fun a : Fin (M f) => (Sum.inl ⟨f, a⟩ : aux_sym_264 σ φ M)) (fun _ => rfl) hR', Sum.elim (fun s => if s.1 = f then r s.1 s.2 else 0) 0, ?_, ?_⟩
  · rintro (⟨g, a⟩ | w)
    · simp only [mvpoly_aeval_eq_lem_55, aux_sym_1845, Sum.elim_inl]
      split_ifs with hg
      · subst hg
        rw [map_mul, map_mul, map_mul, map_prod, prod_eq_lem_39, ← Finset.mul_prod_erase _ _ (Finset.mem_univ g)]
        have h1 := hr g a
        simp only [aux_sym_3563] at h1
        simp only [aux_sym_3563, eval₂Hom_X', auxDef_2379, Sum.elim_inr, map_pow]
        rw [← h1]
        ring
      · simp
    · simp [aux_sym_1845]
  · rw [aux_lem_13604, hq]
    have e : (fun a => (Sum.elim (fun s : Σ g, Fin (M g) => if s.1 = f then r s.1 s.2 else 0) 0
        (Sum.inl ⟨f, a⟩ : aux_sym_264 σ φ M) : WittVector p Ω)) = r f := by
      funext a
      simp
    rw [e]
    rfl

theorem mem_of_prime_lem_33 (hG : mvpolyAevalDef_89) {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n)
    (Q₀ : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) fun _ : σ => n) (k : ℝ) (hQ : Q₀ ∈ submoduleDef_45 p _ (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 k) :
    ∃ R ∈ submoduleDef_45 p (fun _ : aux_sym_264 σ φ M => n) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 (k + 1),
      mvpolyPrimeCoeffDef p n (aux_sym_3563 c X (aux_decl_84 D' N)) (fun w => aux_sym_3563 c X (aux_sym_6262 D' N M w)) (.inr (.inl ())) Q₀ R := by
  classical
  refine mem_of_mvpoly_prime_lem_3 hG p n hn _ _ _ Q₀ (k + 1) ?_
  intro Ω _ _ _ _ x hx
  rw [mvpoly_aeval_eq_lem_55] at hx
  obtain ⟨hu0, -⟩ := coeff_ne_zero_of_prime_lem D' N c x hx
  have hu := WittVector.isUnit_of_coeff_zero_ne_zero _ hu0
  let v : aux_sym_384 fun _ : aux_sym_264 σ φ M => n := ⟨(Sum.inr (Sum.inr ()), 0), hn⟩
  refine ⟨rename (AuxNs2270.aux_decl_674 (fun l : σ => (Sum.inr (Sum.inl l) : aux_sym_264 σ φ M)) fun _ => rfl) Q₀ *
    X v ^ p ^ (n - 1), ?_,
    Sum.elim 0 (Sum.elim (fun l => x (.inl l)) fun _ => Ring.inverse (x (.inr (.inr (.inl ()))))), ?_, ?_⟩
  · have e : ((p ^ (n - 1) : ℕ) : ℝ) * ((1 : aux_sym_264 σ φ M → ℝ) v.1.1 * aux_sym_3308 p v) = 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      simp only [aux_sym_3308, v, Pi.one_apply, one_mul, Nat.cast_pow]
      field_simp
      simp only [Nat.add_sub_cancel]
      ring
    have h1 : rename (AuxNs2270.aux_decl_674 (fun l : σ => (Sum.inr (Sum.inl l) : aux_sym_264 σ φ M)) fun _ => rfl) Q₀ ∈
        submoduleDef_45 p (fun _ : aux_sym_264 σ φ M => n) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 k :=
      AuxNs2270.aux_mem_lem_1915 (φ := fun l : σ => (Sum.inr (Sum.inl l) : aux_sym_264 σ φ M)) (fun _ => rfl) hQ
    have h2 : (X v ^ p ^ (n - 1) : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) fun _ : aux_sym_264 σ φ M => n) ∈
        submoduleDef_45 p (fun _ : aux_sym_264 σ φ M => n) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 (((p ^ (n - 1) : ℕ) : ℝ) * ((1 : aux_sym_264 σ φ M → ℝ) v.1.1 * aux_sym_3308 p v)) :=
      AuxNs2270.aux_mem_lem_382 (AuxNs2270.aux_mem_lem_684 v (p ^ (n - 1)))
    have h := aux_sym_3570 h1 h2
    rwa [e] at h
  · rintro (s | l | w)
    · simp [aux_sym_6262]
    · simp only [aux_sym_6262, Sum.elim_inr, Sum.elim_inl, mvpoly_aeval_eq_lem_55, map_mul]
      simp [aux_sym_3563]
    · simp only [aux_sym_6262, Sum.elim_inr]
      rw [mvpoly_aeval_eq_lem_55, mvpoly_aeval_eq_lem_55, prod_eq_lem_39, prodDef_7, map_prod]
      simp only [map_pow]
      rw [mul_comm (x _), mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  · have hinv : (x (.inr (.inr (.inl ())))).coeff 0 * (Ring.inverse (x (.inr (.inr (.inl ()))))).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, Ring.mul_inverse_cancel _ hu, WittVector.one_coeff_zero]
    rw [map_mul, map_pow, aux_lem_13604, aux_lem_23598]
    simp only [v, Sum.elim_inr, Sum.elim_inl]
    rw [← mul_assoc, mul_comm (_ ^ _), mul_assoc, ← mul_pow, hinv, one_pow, mul_one]

end AuxNs5246

section intermediateFieldDef_7
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ) (c : γ → ℤ)
  (t : σ ⊕ aux_sym_4414 ν ζ φ δ → ℚ)

open Classical in
theorem eq_of_option_lem_65 (hu : t (.inr (.inr (.inl ()))) = 1) (hD : ∀ f, aux_sym_3563 c t (D' f) ≠ 0) (f : Option φ)
    (s : Σ g, Fin (M g)) : aux_sym_3563 c t (aux_sym_1845 D' N M b' f (.inl s)) / aux_sym_3563 c t (aux_decl_84 D' N) =
      if s.1 = f then aux_sym_3563 c t (b' s.1 s.2) / aux_sym_3563 c t (D' s.1) ^ N s.1 else 0 := by
  classical
  simp only [aux_sym_1845, Sum.elim_inl]
  split_ifs with h
  · rw [prod_eq_lem_39, hu, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1)]
    simp only [map_mul, map_prod, map_pow, aux_sym_3563, eval₂Hom_X', auxDef_2379, Sum.elim_inr, hu]
    have h1 : ∏ f' ∈ Finset.univ.erase s.1, (eval₂Hom (Int.castRingHom ℚ) (Sum.elim (fun g => (c g : ℚ)) t)) (D' f') ^ (N f' + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f' _ => pow_ne_zero _ (hD f')
    have h2 := hD s.1
    simp only [aux_sym_3563] at h2
    field_simp
    ring
  · simp

theorem aux_eq_lem_4872 (hd : aux_sym_3563 c t (aux_decl_84 D' N) ≠ 0) (l : σ) :
    aux_sym_3563 c t (aux_sym_6262 D' N M (.inr (.inl l))) / aux_sym_3563 c t (aux_decl_84 D' N) = t (.inl l) := by
  simp only [aux_sym_6262, Sum.elim_inr, Sum.elim_inl, map_mul]
  rw [mul_div_right_comm, div_self hd, one_mul]
  simp [aux_sym_3563]

theorem aux_eq_lem_1812 (hu : t (.inr (.inr (.inl ()))) = 1) (hd : aux_sym_3563 c t (aux_decl_84 D' N) ≠ 0) :
    aux_sym_3563 c t (aux_sym_6262 D' N M (.inr (.inr ()))) / aux_sym_3563 c t (aux_decl_84 D' N) = 1 := by
  have e : aux_sym_3563 c t (aux_decl_84 D' N) = aux_sym_3563 c t (prodDef_7 D' N) := by
    rw [aux_decl_84, map_mul]
    simp [aux_sym_3563, auxDef_2379, hu]
  simp only [aux_sym_6262, Sum.elim_inr]
  rw [e] at hd ⊢
  exact div_self hd

end intermediateFieldDef_7

theorem aux_sym_6652 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    {Q : AuxStruct4 K dep} (h : Q ∈ submoduleDef_45 p dep K ω a) : Q ∈ submoduleDef_45 p dep K ω b :=
  fun _ hm => le_trans (h hm) hab

theorem aux_sym_1680 {ι : Type} {k k' Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hk : k ≤ k') (h : AuxNs296 k Q J F) :
    AuxNs296 k' Q J F := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1.trans hk, h2⟩

theorem exp_le_of_log_lem_6 {a J Q : ℝ} (hQ : 0 < Q) (h : Q * Real.log (max 1 a) ≤ J) : a ≤ Real.exp (J / Q) := by
  have h1 : Real.log (max 1 a) ≤ J / Q := by rw [le_div_iff₀ hQ]; linarith
  calc a ≤ max 1 a := le_max_right _ _
    _ = Real.exp (Real.log (max 1 a)) := (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.2 h1

end AuxNs4370

open AuxNs4370 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core in
theorem aux_lem_16980 : AuxNs4370 := by
  classical
  intro h_step_18872 h_step_20964 aux_sym_7634 aux_sym_10283 h_step_17875 h_step_12022 h_step_50015 δ n hn
  obtain ⟨aux_sym_10311, h_step_54585⟩ := h_step_20964 δ n
  refine ⟨δ * (δ + 1) ^ 4 * (aux_sym_10311 + 1), ?_⟩
  intro γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 aux_sym_6518 k hk h_step_2235 h_step_28818
  have hC : ∀ f : Option φ, ∃ (D' : MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ) (M N : ℕ)
      (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ), auxDef_1961 (mvpolyOptionSumDef_2 𝒜 δ f) (aux_sym_10311 * aux_sym_6518) (aux_sym_5555 aux_sym_10311 aux_sym_6518 k) D' N b :=
    fun f => h_step_18872 _ _ _ (mvpolyOptionSumDef_2 𝒜 δ f) _ _ (𝒜.monic.1.map _) fun i => (𝒜.monic.2 _ i).map _
  choose D' M N b' h_step_35614 using hC
  have hk₂ : 0 < aux_sym_5555 aux_sym_10311 aux_sym_6518 k := Nat.succ_pos _
  have h_step_46593 := fun g : φ => aux_sym_7634 γ σ ν η ζ φ 𝒜 δ k (aux_sym_10311 * aux_sym_6518) (aux_sym_5555 aux_sym_10311 aux_sym_6518 k) (M (some g)) (N (some g)) g
    (D' (some g)) (b' (some g)) hk₂ (h_step_35614 (some g))
  choose aux_sym_8653 hF using h_step_46593
  obtain ⟨aux_sym_8859, hI⟩ := aux_sym_10283 γ σ ν η ζ φ 𝒜 δ k (aux_sym_10311 * aux_sym_6518) (aux_sym_5555 aux_sym_10311 aux_sym_6518 k) (M none) (N none) (D' none) (b' none) hk₂
    (h_step_35614 none)
  let h_step_26501 : Option (Option φ) → aux_sym_264 σ φ M → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ := fun o =>
    o.elim (aux_sym_1845 D' N M b' none) fun o' => o'.elim (aux_sym_6262 D' N M) fun g => aux_sym_1845 D' N M b' (some g)
  let h_step_24177 : Option (Option φ) → aux_sym_4414 ν ζ φ δ := fun o =>
    o.elim (.inr (.inr (none, .inr (.inr 1)))) fun o' => o'.elim (.inr (.inl ())) fun g => .inr (.inr (some g, .inr (.inr 1)))
  let aux_sym_3804 : Option (Option (Option φ) × aux_sym_264 σ φ M) → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ := fun o =>
    o.elim (aux_decl_84 D' N) fun w => h_step_26501 w.1 w.2
  choose aux_sym_9174 hS using fun i => h_step_12022 γ (σ ⊕ aux_sym_4414 ν ζ φ δ) (aux_sym_3804 i)
  set k' := 2 * k + 2 * aux_sym_5555 aux_sym_10311 aux_sym_6518 k + 2 + ∑ g, aux_sym_8653 g + aux_sym_8859 + ∑ i, aux_sym_9174 i with hk'
  have h_step_10240 : ∀ g, aux_sym_8653 g ≤ k' := fun g => by
    have := Finset.single_le_sum (f := aux_sym_8653) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g); omega
  have h_step_16911 : ∀ i, aux_sym_9174 i ≤ k' := fun i => by
    have := Finset.single_le_sum (f := aux_sym_9174) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
  obtain ⟨κ, hκ⟩ := h_step_50015 σ (aux_sym_4414 ν ζ φ δ) (aux_sym_264 σ φ M) (Option φ) n k' hn (by omega)
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨J₀', Q', h_step_31185⟩ := hκ m
  choose h_step_40850 aux_sym_5635 hS' using fun i => hS i Q'
  refine ⟨J₀' + 2 * k + 2 * Q' * aux_sym_8859 + 1 + ∑ i, h_step_40850 i, 2 * Q' * aux_sym_8859 + 1 + ∑ i, aux_sym_5635 i, ?_⟩
  intro J c t aux_sym_10389 aux_sym_5952 hc h_step_50921 h_step_7003 hD0 hsep hM hMb L _ _ _ ϑ Ps cls w τ h_step_43967 hWs h_step_19332 aux_sym_4395 hbv hPs h_step_4334 h_step_8154 hyv aux_sym_6080
    h_step_9445 aux_sym_4336
  set aux_sym_2117 : ℝ := ((2 * Q' * aux_sym_8859 + 1 + ∑ i, aux_sym_5635 i : ℕ) : ℝ) with h_step_32094
  have hJ' := aux_sym_5952
  push_cast at hJ'
  have h_step_19081 : 0 ≤ ∑ i, (h_step_40850 i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_step_1917 : 0 ≤ ∑ i, (aux_sym_5635 i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_step_14231 : (0 : ℝ) ≤ Q' * aux_sym_8859 := by positivity
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ1 : 1 ≤ J := by linarith
  have h_step_35628 : 0 ≤ J := by linarith
  have h_step_8187 : 1 ≤ aux_sym_2117 := by rw [h_step_32094]; push_cast; linarith
  have h_step_18664 : 0 < aux_sym_2117 := by linarith
  have aux_sym_2101 : ∀ z : ℤ, 0 ≤ aux_sym_17 z := fun z => Real.log_nonneg (le_max_left _ _)
  have h_step_15598 : ∀ g, aux_sym_17 (c g) ≤ J := fun g => le_trans (le_mul_of_one_le_left (aux_sym_2101 _) h_step_8187) (hc g)
  have h_step_22712 : ∀ i, (aux_sym_5635 i : ℝ) ≤ aux_sym_2117 := fun i => by
    rw [h_step_32094]
    exact_mod_cast (by have := Finset.single_le_sum (f := aux_sym_5635) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega)
  have h_step_18954 : ∀ i, (h_step_40850 i : ℝ) ≤ J := fun i => by
    have := Finset.single_le_sum (f := fun i => (h_step_40850 i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith
  have h_step_13127 : ∀ i g, (aux_sym_5635 i : ℝ) * aux_sym_17 (c g) ≤ J := fun i g => (mul_le_mul_of_nonneg_right (h_step_22712 i) (aux_sym_2101 _)).trans (hc g)
  have h_step_26073 : aux_decl_575 𝒜 δ k J c t L ϑ := ⟨⟨h_step_2235, h_step_28818⟩, ⟨hJ1, h_step_15598, h_step_7003⟩, ⟨h_step_50921, hD0, hsep⟩, ⟨h_step_43967, hWs, h_step_19332, aux_sym_4395⟩, hbv⟩
  have hY := fun g : φ => hF g J c t L ϑ (Ps.filter fun q => cls q = g) w h_step_26073
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => Real.log_natCast_nonneg _).trans
      h_step_4334) (fun q hq => by obtain ⟨hq', rfl⟩ := Finset.mem_filter.1 hq; exact h_step_8154 q hq')
  choose auxDef_4256 h_step_25392 h_step_32150 h_step_18346 h_step_55134 using hY
  set h := J / aux_sym_2117 with hh
  have aux_sym_8602 : 0 ≤ h := div_nonneg h_step_35628 h_step_18664.le
  obtain ⟨aux_sym_404, h_step_15858, h_step_7946, h_step_1468, h_step_2153⟩ := hI J c t L ϑ τ h h_step_26073 aux_sym_8602 (fun i => exp_le_of_log_lem_6 h_step_18664 (hyv i))
    (fun i => exp_le_of_log_lem_6 h_step_18664 (aux_sym_6080 i))
  let t' : σ ⊕ aux_sym_4414 ν ζ φ δ → ℚ :=
    Sum.elim (fun l => t (.inl l)) (Sum.elim (fun l => t (.inr l)) (Sum.elim (fun _ => 1) fun s => s.1.elim aux_sym_404 auxDef_4256 s.2))
  have h_step_1781 : t' ∘ aux_sym_6542 = t := by funext l; rcases l with l | l <;> rfl
  have h_step_48561 : ∀ f, aux_sym_3563 c t' (D' f) ≠ 0 := fun f => by
    cases f with
    | none => exact (h_step_2153 t' h_step_1781 fun _ => rfl).1
    | some g => exact (h_step_55134 g t' h_step_1781 fun _ => rfl).1
  have hu : t' (.inr (.inr (.inl ()))) = 1 := rfl
  have hden : aux_sym_3563 c t' (aux_decl_84 D' N) ≠ 0 := by
    rw [prod_eq_lem_39, hu, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun f _ => pow_ne_zero _ (h_step_48561 f)
  have h_step_30767 : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero 𝒜.monic.1 h0] at aux_sym_4395
      simp [aux_sym_7206] at aux_sym_4395
    · exact h0
  have h_step_3248 : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
  refine h_step_31185 J t' (aux_sym_3563 c X (aux_decl_84 D' N)) (fun o w => aux_sym_3563 c X (h_step_26501 o w)) h_step_24177
    (fun q => if q ∈ Ps then some (cls q) else none) aux_sym_10389 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
  · linarith
  · rintro (l | l | ⟨⟩ | ⟨_ | g, v⟩)
    · exact (h_step_7003 (.inl l)).trans (mul_le_mul_of_nonneg_right h_step_3248 h_step_35628)
    · exact (h_step_7003 (.inr l)).trans (mul_le_mul_of_nonneg_right h_step_3248 h_step_35628)
    · show Height.logHeight₁ (1 : ℚ) ≤ _
      rw [Height.logHeight₁_one]
      positivity
    · exact (h_step_15858 v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : aux_sym_8859 ≤ k')) h_step_35628)
    · exact (h_step_25392 g v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_10240 g) h_step_35628)
  · exact aux_sym_1680 (h_step_16911 none) (hS' none J c (h_step_18954 _) (h_step_13127 _))
  · intro o w'
    exact aux_sym_1680 (h_step_16911 (some (o, w'))) (hS' (some (o, w')) J c (h_step_18954 _) (h_step_13127 _))
  · rw [mvpoly_aeval_eq_lem_55]
    exact hden
  · rintro (_ | _ | g)
    · exact h_step_7946
    · exact one_ne_zero
    · exact h_step_32150 g
  · intro q w'
    rw [mvpoly_aeval_eq_lem_55, mvpoly_aeval_eq_lem_55]
    by_cases hq : q ∈ Ps
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l
      · show 0 ≤ padicValRat q (aux_sym_3563 c t' (aux_sym_1845 D' N M b' (some (cls q)) (.inl s)) / aux_sym_3563 c t' (aux_decl_84 D' N))
        rw [eq_of_option_lem_65 D' N M b' c t' hu h_step_48561]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (h_step_55134 (cls q) t' h_step_1781 fun _ => rfl).2 q (Finset.mem_filter.2 ⟨hq, rfl⟩) a
        · simp
      · show 0 ≤ padicValRat q (aux_sym_3563 c t' 0 / _)
        simp
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l | u
      · show 0 ≤ padicValRat q (aux_sym_3563 c t' 0 / _)
        simp
      · show 0 ≤ padicValRat q (aux_sym_3563 c t' (aux_sym_6262 D' N M (.inr (.inl l))) / _)
        rw [aux_eq_lem_4872 D' N M c t' hden]
        exact hPs q hq l
      · show 0 ≤ padicValRat q (aux_sym_3563 c t' (aux_sym_6262 D' N M (.inr (.inr ()))) / _)
        rw [aux_eq_lem_1812 D' N M c t' hu hden]
        simp
  · have h_step_10560 : 2 * ((Q' : ℝ) * aux_sym_8859) ≤ aux_sym_2117 := by rw [h_step_32094]; push_cast; linarith
    have e2 : h * aux_sym_2117 = J := by rw [hh]; field_simp
    have hQe : (Q' : ℝ) * (aux_sym_8859 * (h + 1)) ≤ J :=         by nlinarith [mul_le_mul_of_nonneg_left h_step_10560 aux_sym_8602]
    intro w'
    rw [mvpoly_aeval_eq_lem_55, mvpoly_aeval_eq_lem_55]
    have hbound : |((aux_sym_3563 c t' (h_step_26501 none w') / aux_sym_3563 c t' (aux_decl_84 D' N) : ℚ) : ℝ)| ≤ Real.exp (aux_sym_8859 * (h + 1)) := by
      rcases w' with s | l
      · show |((aux_sym_3563 c t' (aux_sym_1845 D' N M b' none (.inl   s)) / aux_sym_3563 c t' (aux_decl_84 D' N) : ℚ) : ℝ)| ≤ _
        rw [eq_of_option_lem_65 D' N M b' c t' hu h_step_48561]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (h_step_2153 t' h_step_1781 fun _ => rfl).2          a
        · simp only [Rat.cast_zero, abs_zero]
          positivity
      · show |((aux_sym_3563 c t' 0 / _ : ℚ) : ℝ)| ≤ _
        simp only [map_zero, zero_div, Rat.cast_zero,        abs_zero]
        positivity
    have hmax : max 1 |((aux_sym_3563 c t' (h_step_26501 none w')      / aux_sym_3563 c t' (aux_decl_84 D' N) : ℚ) : ℝ)| ≤ Real.exp (aux_sym_8859 * (h + 1)) :=
      max_le (Real.one_le_exp (by positivity)) hbound
    calc (Q' : ℝ) * Real.log (max 1 |((aux_sym_3563 c t'          (h_step_26501 none w') / aux_sym_3563 c t' (aux_decl_84 D' N) : ℚ) : ℝ)|)
        ≤ Q' * (aux_sym_8859 * (h + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ Real.log (Real.exp (aux_sym_8859 * (h +        1))) := Real.log_le_log (by positivity) hmax
            _ = _ := Real.log_exp _
      _ ≤ J := hQe
  · have hfin : ∑ᶠ q : Nat.Primes, (padicValRat q (t' (.inr (h_step_24177 (some (if q ∈ Ps then some (cls q) else none))))) : ℝ) *
        Real.log (q : ℕ) = ∑ q ∈ Ps, (padicValRat q (auxDef_4256 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceIte]
        rfl
      · intro q hq
        rw [Function.mem_support] at hq
        by_contra hq'
        apply hq
        simp only [Finset.mem_coe] at hq'
        simp only [hq', ↓reduceIte]
        show (padicValRat q (1 : ℚ) : ℝ) * _ = 0
        simp
    rw [hfin]
    have h_step_12338 : ∀ q ∈ Ps, (aux_sym_7136 (w q) q (𝒜.aux_decl_460 c t ϑ (cls q)) - 1 -
        if 𝒜.aux_sym_6848 (cls q) then ((δ * (δ + 1) ^ 4 * (aux_sym_10311 + 1) : ℕ) : ℝ) * (aux_sym_6518 + 1) else 0) * Real.log (q : ℕ) ≤
        (padicValRat q (auxDef_4256 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      have h1 := h_step_18346 (cls q) q (Finset.mem_filter.2 ⟨hq, rfl⟩)
      refine le_trans ?_ h1
      have : (aux_sym_905 δ (𝒜.aux_sym_6848 (cls q)) : ℝ) * (((aux_sym_10311 * aux_sym_6518 : ℕ) : ℝ) + 1) ≤
          if 𝒜.aux_sym_6848 (cls q) then ((δ * (δ + 1) ^ 4 * (aux_sym_10311 + 1) : ℕ) : ℝ) * (aux_sym_6518 + 1) else 0 := by
        unfold aux_sym_905
        split_ifs
        · push_cast
          have hd : (0 : ℝ) ≤ δ * (δ + 1) ^ 4 := by positivity
          have hc0 : (0 : ℝ) ≤ aux_sym_10311 := Nat.cast_nonneg _
          have h_step_18868 : (0 : ℝ) ≤ aux_sym_6518 := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd hc0, mul_nonneg hd h_step_18868]
        · simp
      push_cast at this ⊢
      linarith
    have hsum := Finset.sum_le_sum h_step_12338
    have h_step_26935 : 0 < ‖τ (𝒜.aux_decl_460 c t ϑ 𝒜.inf)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (hbv _))
    have h_step_46113 : 0 < |(aux_sym_404 (.inr (.inr 1)) : ℝ)| := abs_pos.2 (by exact_mod_cast h_step_7946)
    have aux_sym_5417 : Real.log |(aux_sym_404 (.inr (.inr 1)) : ℝ)| ≤ Real.log 2 + Real.log ‖τ (𝒜.aux_decl_460 c t ϑ 𝒜.inf)‖ := by
      rw [← Real.log_mul two_ne_zero h_step_26935.ne']
      exact Real.log_le_log h_step_46113 h_step_1468
    have aux_sym_7560 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast hk
    have aux_sym_969 : 2 * (k : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k ≤ k')
    have h_step_28526 : 2 * (k : ℝ) ≤ J := by linarith
    have aux_sym_2075 : J / k' ≤ J / (2 * k) := div_le_div_of_nonneg_left h_step_35628 (by positivity) aux_sym_969
    have h_step_6520 : J / (2 * k) = J / k - J / (2 * k) := by field_simp; ring
    have h1 : 1 ≤ J / (2 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
    show J / k' ≤ _ - Real.log |((aux_sym_404 (.inr (.inr 1)) : ℚ) : ℝ)|
    linarith
  · exact hMb.trans (mul_le_mul_of_nonneg_right h_step_3248 h_step_35628)
  · intro p _ hp h_step_41104
    obtain ⟨Q₀, R, h_step_17208, h_step_17065, hR⟩ := aux_sym_4336 p (by omega) h_step_41104
    have hprime : ∀ f : Option φ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) Ω] [CharP Ω p]
        (x : aux_sym_3628 p (σ ⊕ aux_sym_4414 ν ζ φ δ) Ω) (r : aux_sym_3628 p (Fin (M f)) Ω), (aux_sym_3563 c x (D' f)).coeff 0 ≠ 0 →
        (∀ a, aux_sym_3563 c x (D' f) ^ N f * r a = aux_sym_3563 c x (b' f a)) →
        ∃ R' ∈ submoduleDef_45 p (fun _ : Fin (M f) => n) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 ((2 * aux_sym_5555 aux_sym_10311 aux_sym_6518 k + 2 : ℕ) : ℝ),
          ev _ _ (fun l => x (.inl l)) Q₀ = (x (aux_sym_2944 f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R' :=
      fun f Ω _ _ _ _ x r hx hr => h_step_54585 γ σ ν η ζ φ 𝒜 aux_sym_6518 k (M f) (N f) f (D' f) (b' f) c p Ω x r Q₀
        (R (f.getD 𝒜.inf)) hn h_step_30767 (fun i => h_step_28818 _ i) (h_step_35614 f) h_step_50921 (hR _).1 (hR _).2.1 (hR _).2.2 hx hr
    have hK1 : ((2 * aux_sym_5555 aux_sym_10311 aux_sym_6518 k + 2 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * aux_sym_5555 aux_sym_10311 aux_sym_6518 k + 2 ≤ k')
    have hK2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    have h_step_22216 : ∀ o : Option (Option φ), ∃ R' ∈ submoduleDef_45 p (fun _ : aux_sym_264 σ φ M => n) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 (k' : ℝ),
        mvpolyPrimeCoeffDef p n (aux_sym_3563 c X (aux_decl_84 D' N)) (fun w => aux_sym_3563 c X (h_step_26501 o w)) (h_step_24177 o) Q₀ R' := by
      rintro (_ | _ | g)
      · obtain ⟨R', h1, h2⟩ := mem_of_prime_coeff_lem D' N M b' c h_step_17875 n hn none Q₀ _ (hprime none)
        exact ⟨R', aux_sym_6652 hK1 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := mem_of_prime_lem_33 D' N M c h_step_17875 n hn Q₀ k h_step_17065
        exact ⟨R', aux_sym_6652 hK2 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := mem_of_prime_coeff_lem D' N M b' c h_step_17875 n hn (some g) Q₀ _ (hprime (some g))
        exact ⟨R', aux_sym_6652 hK1 h1, h2⟩
    choose h_step_14526 h_step_843 using h_step_22216
    exact ⟨Q₀, h_step_14526, h_step_17208, aux_sym_6652 h_step_3248 h_step_17065, h_step_843⟩

end aux_sym_5167.aux_sym_10678.Loc
