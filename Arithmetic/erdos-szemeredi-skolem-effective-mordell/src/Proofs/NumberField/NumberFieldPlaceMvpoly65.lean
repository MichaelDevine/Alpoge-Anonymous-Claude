module
public import Proofs.WittVector.WittSubmoduleRingHom

@[expose] public section

noncomputable section

open NumberField Module aux_sym_4157
open aux_sym_5167.aux_sym_349 (aux_sym_7133)

namespace aux_sym_5167.aux_sym_3096

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section aux_sym_8699

variable {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] {ζ : Type} {e : ζ → A}

private def AuxNs4421 (p : ℕ) [Fact p.Prime] (e : ζ → A) (γ : ℝ) (r : primeDef_94 p A) : Prop :=
  ∃ R ∈ submoduleDef_45 p (fun _ : ζ => 2) (aux_sym_1256.aux_sym_7932 p) 1 γ,
    ∀ y : AuxNs2342 p A, r y = ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ζ => 2) (fun i => y (e i)) R

private theorem AuxNs4421.mono {γ γ' : ℝ} {r : primeDef_94 p A} (h : AuxNs4421 p e γ r) (hγ : γ ≤ γ') :
    AuxNs4421 p e γ' r := by
  obtain ⟨R, hR, hr⟩ := h
  exact ⟨R, aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hR a ha).trans hγ, hr⟩

private theorem AuxNs4421.mul {γ γ' : ℝ} {r s : primeDef_94 p A} (hr : AuxNs4421 p e γ r) (hs : AuxNs4421 p e γ' s) :
    AuxNs4421 p e (γ + γ') (r * s) := by
  obtain ⟨R, hR, hr⟩ := hr
  obtain ⟨S, hS, hs⟩ := hs
  exact ⟨R * S, aux_sym_3570 hR hS, fun y => by rw [Pi.mul_apply, hr, hs, map_mul]⟩

private theorem aux_lem_4597 : AuxNs4421 p e 0 1 :=
  ⟨1, by simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p (fun _ : ζ => 2) (aux_sym_1256.aux_sym_7932 p) 1 0)) 0,
    fun y => by simp⟩

private def auxDef_5822 (i : ζ) (j : ℕ) (hj : j < 2) : aux_sym_384 fun _ : ζ => 2 := ⟨(i, j), hj⟩

private theorem coeff_lem_85 (i : ζ) {j : ℕ} (hj : j < 2) :
    AuxNs4421 p e ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ 2) fun y : AuxNs2342 p A => (y (e i)).coeff j := by
  refine ⟨MvPolynomial.X (auxDef_5822 i j hj), aux_sym_6919.2 fun a ha => ?_, fun y => by simp only [ev, aeval_X]; rfl⟩
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [aux_sym_377, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul]
    exact le_refl _
  · exact absurd rfl ha

private theorem card_coeff_of_multiset_lem {Z : Set A} (aux_sym_5944 : Z ⊆ Set.range e) {j : ℕ} (hj : j < 2) (s : Multiset A)
    (hs : ∀ z ∈ s, z ∈ Z) :
    AuxNs4421 p e (s.card * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ 2))
      (s.map fun z => fun y : AuxNs2342 p A => (y z).coeff j).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using (aux_lem_4597 : AuxNs4421 p e 0 1)
  | cons a s ih =>
    obtain ⟨i, rfl⟩ := aux_sym_5944 (hs _ (Multiset.mem_cons_self _ s))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine ((coeff_lem_85 i hj).mul (ih fun z hz => hs z (Multiset.mem_cons_of_mem hz))).mono (le_of_eq ?_)
    push_cast
    ring

private theorem aux_lem_1092 {Z : Set A} (aux_sym_5944 : Z ⊆ Set.range e) {n : ℕ} {r : primeDef_94 p A}
    (hr : r ∈ submoduleDef_114 p Z n) : AuxNs4421 p e (n / p) r := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨s, t, hs, ht, hn, rfl⟩ := hr
    have h0 : (⇑(aux_decl_236 p) : A → primeDef_94 p A) = fun z y => (y z).coeff 0 := by
      funext z y
      simp
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hn' : (s.card : ℝ) + p * t.card ≤ n := by exact_mod_cast hn
    rw [h0]
    refine ((card_coeff_of_multiset_lem aux_sym_5944 (j := 0) (by norm_num) s hs).mul
      (card_coeff_of_multiset_lem aux_sym_5944 (j := 1) (by norm_num) t ht)).mono ?_
    rw [le_div_iff₀ hp]
    calc _ = (s.card : ℝ) + p * t.card := by field_simp; ring
      _ ≤ n := hn'
  | zero => exact ⟨0, Submodule.zero_mem _, fun y => by simp⟩
  | add r s _ _ hr hs =>
    obtain ⟨R, hR, hr⟩ := hr
    obtain ⟨S, hS, hs⟩ := hs
    exact ⟨R + S, Submodule.add_mem _ hR hS, fun y => by rw [Pi.add_apply, hr, hs, map_add]⟩
  | smul c r _ hr =>
    obtain ⟨R, hR, hr⟩ := hr
    exact ⟨c • R, Submodule.smul_mem _ c hR, fun y => by rw [Pi.smul_apply, hr, map_smul]⟩

end aux_sym_8699

private def aux_sym_8918 {ι A S : Type} [CommRing A] [CommRing S] {g : ι → A}
    (hg : Function.Surjective (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) (x : ι → S)
    (hx : mvpolyIdealAevalDef_10 (RingHom.ker (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) x) : A →+* S :=
  (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom.liftOfSurjective hg
    ⟨(aeval x).toRingHom, fun q hq => RingHom.mem_ker.2 (hx q hq)⟩

private theorem eq_of_mvpoly_ring_hom_lem_22 {ι A S : Type} [CommRing A] [CommRing S] {g : ι → A}
    (hg : Function.Surjective (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) (x : ι → S)
    (hx : mvpolyIdealAevalDef_10 (RingHom.ker (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) x) (l : ι) : aux_sym_8918 hg x hx (g l) = x l := by
  have h := RingHom.liftOfSurjective_comp_apply (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom hg
    ⟨(aeval x).toRingHom, fun q hq => RingHom.mem_ker.2 (hx q hq)⟩ (X l)
  simpa [aux_sym_8918] using h

theorem place_exp_le_of_number_field_lem_2 (h_step_50015 : numberFieldPlaceMvpolyDef_12) {A φ : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    [Finite φ] {Z : φ → Set A} (aux_sym_5944 : ∀ f, (Z f).Finite) {β : φ → A} (hβ : ∀ f, IsUnit (β f))
    (h_step_39156 : primeDef_55 Z β) {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {d : ℕ}
    (hd : ∀ o, finrank ℚ (F o) = d) {J : Ω → ℝ} (t : ∀ o, A →+* F o)
    (ht' : ∀ a : A, ∃ C : ℝ, ∀ o, ht (t o a) ≤ C * max 1 (J o)) (aux_sym_5952 : ∀ o, 1 ≤ J o) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → φ) (b : FinitePlace (F o) → φ), aux_sym_7133 (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ Z (b w), w (t o z) ≤ 1) → (∀ v, ∀ z ∈ Z (a v), v (t o z) ≤ Real.exp (ρ * J o)) →
      numberFieldPlaceLogDef_2 (fun f => t o (β f)) a b < δ * J o := by
  classical
  have : Fintype φ := Fintype.ofFinite φ
  obtain ⟨k, hk⟩ := h_step_39156
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ A).FG)
  let T : Finset A := s ∪ (Set.finite_iUnion aux_sym_5944).toFinset ∪ Finset.univ.image β ∪ {0}
  have h_step_53037 : ∀ a ∈ s, a ∈ T := fun a ha => by simp [T, ha]
  have hZT : ∀ f, ∀ a ∈ Z f, a ∈ T := fun f a ha => by
    simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_iUnion]
    exact Or.inl (Or.inl (Or.inr ⟨f, ha⟩))
  have h_step_45884 : ∀ f, β f ∈ T := fun f => by simp [T]
  have h_step_40164 : (0 : A) ∈ T := by simp [T]
  have hg : Function.Surjective (aeval Subtype.val : MvPolynomial T ℤ →ₐ[ℤ] A) := by
    rw [← AlgHom.range_eq_top, aeval_range, eq_top_iff, ← hs]
    exact Algebra.adjoin_mono fun a ha => ⟨⟨a, h_step_53037 a ha⟩, rfl⟩
  let I : Ideal (MvPolynomial T ℤ) := RingHom.ker (aeval Subtype.val : MvPolynomial T ℤ →ₐ[ℤ] A)
  have hlift : ∀ {S : Type} [CommRing S] (x : T → S) (hx : mvpolyIdealAevalDef_10 I x) (l : T), aux_sym_8918 hg x hx l.1 = x l :=
    fun x hx l => eq_of_mvpoly_ring_hom_lem_22 hg x hx l
  let z : φ → T → T := fun f i => if (i : A) ∈ Z f then i else ⟨0, h_step_40164⟩
  let β' : φ → T := fun f => ⟨β f, h_step_45884 f⟩
  have h_step_35169 : mvpolyIdealPrimeDef_2 I z β' k := by
    intro p _ hp x₀ hx₀ _
    obtain ⟨Φ, h_step_6692, hΦ⟩ := hk p hp (aux_sym_8918 hg x₀ hx₀)
    choose r hr h_step_51000 using hΦ
    have hrep : ∀ f, AuxNs4421 p (fun i => (z f i : A)) (k : ℝ) (r f) := fun f => by
      have h := aux_lem_1092 (e := fun i => (z f i : A))
        (fun a ha => ⟨⟨a, hZT f a ha⟩, by simp [z, ha]⟩) (hr f)
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      rwa [Nat.cast_mul, mul_div_assoc, div_self hp0, mul_one] at h
    choose R hR h_step_33797 using hrep
    have key : ∀ x (hx : mvpolyIdealAevalDef_10 I x) f, aux_sym_530 p z β' R x f = Φ (aux_sym_8918 hg x hx) := by
      intro x hx f
      have e1 : x (β' f) = aux_sym_8918 hg x hx (β f) := (hlift x hx (β' f)).symm
      have e2 : (fun i => x (z f i)) = fun i => aux_sym_8918 hg x hx (z f i : A) :=
        funext fun i => (hlift x hx _).symm
      show (x (β' f)).coeff 0 ^ p * ev _ _ (fun i => x (z f i)) (R f) = _
      rw [e1, e2, h_step_51000 f]
      simp only [Pi.mul_apply, Pi.pow_apply, coeff_eq_lem_84, h_step_33797 f]
    refine ⟨R, hR, fun f => ?_, fun x hx _ f f' => by rw [key x hx f, key x hx f']⟩
    rw [key x₀ hx₀ f]
    exact h_step_6692
  choose aux_sym_2554 hCf using ht'
  obtain ⟨ρ, hρ, h_step_39170⟩ := h_step_50015 T T φ I z β' k h_step_35169 d δ hδ (∑ l : T, max 0 (aux_sym_2554 l))
  refine ⟨ρ, hρ, fun o a b h_step_54600 hb ha => ?_⟩
  have h_step_35628 : 0 ≤ J o := zero_le_one.trans (aux_sym_5952 o)
  refine h_step_39170 (F o) (hd o) (J o) (fun l => t o l) a b h_step_54600 ?_ ?_ ?_ ?_ ?_
  · intro q hq
    have h := MvPolynomial.comp_aeval_apply (f := (Subtype.val : T → A)) (t o).toIntAlgHom q
    rw [RingHom.mem_ker.1 hq, map_zero] at h
    exact h.symm
  · intro l
    calc ht (t o l) ≤ aux_sym_2554 l * max 1 (J o) := hCf l o
      _ = aux_sym_2554 l * J o := by rw [max_eq_right (aux_sym_5952 o)]
      _ ≤ max 0 (aux_sym_2554 l) * J o := mul_le_mul_of_nonneg_right (le_max_right _ _) h_step_35628
      _ ≤ (∑ l : T, max 0 (aux_sym_2554 l)) * J o := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun l : T => max 0 (aux_sym_2554 l)) (fun _ _ => le_max_left _ _) (Finset.mem_univ l)) h_step_35628
  · exact fun f => ((hβ f).map (t o)).ne_zero
  · intro w i
    by_cases h : (i : A) ∈ Z (b w)
    · simpa [z, h] using hb w _ h
    · simp [z, h]
  · intro v i
    by_cases h : (i : A) ∈ Z (a v)
    · simpa [z, h] using ha v _ h
    · simpa [z, h] using (Real.exp_pos _).le

end aux_sym_5167.aux_sym_3096
