import Proofs.MvPolynomial.MvpolyPolyLaurent5

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
open AuxNs3968 (AuxNs2916)
open AuxNs5282 (aux_decl_124 AuxNs923 AuxNs3650 aux_sym_8060 shift)

private lemma of_laurent_alg_hom_lem_5 {A : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : A} {u : AuxNs1909 k d}
    (h : aux_decl_124 u.1 φ f = 0) (x : A →ₐ[ℂ] ℂ) : (u.F (x φ)).IsRoot (x f) := by
  have hx := congrArg x h
  simp only [aux_decl_124, map_add, map_sub, map_pow, map_sum, map_smul, map_mul, map_zero, smul_eq_mul] at hx
  simpa [AuxNs1909.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul, mul_assoc] using hx

private lemma of_laurent_subalgebra_lem_4 {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {u : AuxNs1909 k d} {T : ℂ}
    (aux_sym_8186 : AuxNs5282.polyLaurentSubalgebraDef_2) (hA : AuxNs923 A γ) (hk : 0 < k) (hu : AuxNs3650 φ f u)
    (hcard : k ≤ (aux_sym_8060 φ T).ncard) (hinj : InjOn (fun x => x f) (aux_sym_8060 φ T)) : (u.F T).Separable := by
  classical
  obtain ⟨-, -, hfin, hF⟩ := aux_sym_8186 A γ k φ f hA hk hu.1 hu.2.1
  obtain ⟨h_step_16576, aux_sym_8921, -⟩ := (hF d u hu.2.2.1).2 T
  have aux_sym_8036 : u.F T ≠ 0 := h_step_16576.ne_zero
  have hs : ((hfin T).toFinset.image fun x => x f).card = (aux_sym_8060 φ T).ncard := by
    rw [Finset.card_image_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj),
      Set.ncard_eq_toFinset_card _ (hfin T)]
  have hsub : ((hfin T).toFinset.image fun x => x f) ⊆ (u.F T).roots.toFinset := by
    intro y hy
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Multiset.mem_toFinset, mem_roots aux_sym_8036]
    have := of_laurent_alg_hom_lem_5 hu.2.2.1 x
    rwa [show x φ = T from hx] at this
  have h1 := Finset.card_le_card hsub
  have h2 := Multiset.toFinset_card_le (u.F T).roots
  have h3 := Polynomial.card_roots' (u.F T)
  have hnd : (u.F T).roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  exact (nodup_roots_iff_of_splits aux_sym_8036 (IsAlgClosed.splits _)).mp hnd

private lemma mvpoly_complex_eq_lem_7 {k : ℕ} (Q : MvPolynomial (Fin k) ℂ) (p : Fin k → ℂ) :
    MvPolynomial.aeval (fun j (q : Fin k → ℂ) => q j) Q p = MvPolynomial.eval p Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

private lemma ne_zero_of_mvpoly_complex_lem_2 {k : ℕ} {Q : MvPolynomial (Fin k) ℂ} {p : Fin k → ℂ}
    (h : MvPolynomial.eval p Q ≠ 0) : Q ≠ 0 := by
  rintro rfl
  simp at h

theorem aux_lem_33274 : auxDef_955 := by
  intro e aux_sym_9871 h_step_23817 hsep g n k d M a' hM hk hd
  obtain ⟨hC, aux_sym_2202⟩ := hM
  have aux_sym_6142 : 0 < k := by omega
  have aux_sym_446 := e.fld_1119 g ℂ M.toAuxStruct209 hC
  have hA : AuxNs923 M.ring g := e.aux_sym_4016.1 g M.toAuxStruct209 hC
  have hmono : ∀ (j : ℕ) (b : Fin j → ℂ), 2 * g ≤ j →
      shift M.toAuxStruct209 j b ∈ M.ring ∧ AuxNs2916 j (shift M.toAuxStruct209 j b) :=
    fun j b hj => (aux_sym_446.2.2.2.1 j hj _).2 ⟨b, rfl⟩
  let f : M.ring := ⟨_, (hmono (k + 1) a' (by omega)).1⟩
  let φ : (Fin k → ℂ) → M.ring := fun a => ⟨_, (hmono k a (by omega)).1⟩
  have aux_sym_7039 := e.points ℂ g M.toAuxStruct209 hC
  choose x hx using fun i => (aux_sym_7039.2 (M.val i) (aux_sym_2202 i)).1
  have aux_sym_1515 : ∀ a (v : AuxNs3673 k d n), complexDef_658 M a a' v → ∀ i, v.2 i = (x i (φ a), x i f) := by
    intro a v aux_sym_6589 i
    rw [aux_sym_6589.2 i, hx, hx]
  have h_step_42557 : Function.Injective M.val → Function.Injective x := by
    intro hinj i j hij
    apply hinj
    funext l
    have hl := congrArg (fun χ : M.ring →ₐ[ℂ] ℂ => χ ⟨M.f l, Algebra.subset_adjoin ⟨l, rfl⟩⟩) hij
    simp only [hx] at hl
    rwa [(aux_sym_7039.2 _ (aux_sym_2202 i)).2.1 l, (aux_sym_7039.2 _ (aux_sym_2202 j)).2.1 l] at hl
  let S : Subalgebra ℂ ((Fin k → ℂ) → ℂ) := (MvPolynomial.aeval fun j (q : Fin k → ℂ) => q j).range
  have hconst : ∀ c : ℂ, (fun _ : Fin k → ℂ => c) ∈ S := fun c =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.C c, by ext p; rw [mvpoly_complex_eq_lem_7]; simp⟩
  have h_step_40667 : ∀ j, (fun p : Fin k → ℂ => p j) ∈ S := fun j =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, by ext p; rw [mvpoly_complex_eq_lem_7]; simp⟩
  have aux_sym_8159 : ∀ h ∈ S, ∃ Q : MvPolynomial (Fin k) ℂ, ∀ p, h p = MvPolynomial.eval p Q := by
    rintro h ⟨Q, rfl⟩
    exact ⟨Q, fun p => mvpoly_complex_eq_lem_7 Q p⟩
  obtain ⟨u, h_step_12181, τ, -, -, -, hu⟩ := aux_sym_9871 g n k d (Fin k → ℂ) S M.aux_sym_7455 (fun _ => M) id (fun _ => a') aux_sym_6142
    (by omega) hd (fun _ => ⟨⟨hC, aux_sym_2202⟩, rfl⟩) (fun _ => hconst _) h_step_40667 (fun _ => hconst _)
  let M₀ : aux_sym_126 ℂ g 0 := ⟨M.toAuxStruct209, Fin.elim0⟩
  obtain ⟨u₀, aux_sym_10320, h_step_19962, -, -, -, h_step_22970⟩ := aux_sym_9871 g 0 k d (Fin k → ℂ) S M.aux_sym_7455 (fun _ => M₀) id (fun _ => a') aux_sym_6142
    (by omega) hd (fun _ => ⟨⟨hC, fun i => i.elim0⟩, rfl⟩) (fun _ => hconst _) h_step_40667 (fun _ => hconst _)
  choose h_step_10663 h_step_9247 using fun i => aux_sym_8159 _ (τ i).2
  obtain ⟨Θ, hΘ⟩ := aux_sym_8159 _ aux_sym_10320.2
  by_cases hic : IsIntegrallyClosed M.ring
  swap
  · refine ⟨1, one_ne_zero, fun a v _ aux_sym_6589 => ?_⟩
    have hN := (e.aux_sym_2261 M.ring g k d (φ a) f v.1 hA aux_sym_6142 (aux_sym_6589.1 (φ a) f rfl rfl)).1
    exact ⟨fun h => absurd (hN.1 h) hic, ⟨fun h => absurd (hN.1 h.1) hic, fun h => absurd h.1 hic⟩,
      fun h => absurd h.1 hic⟩
  obtain ⟨φ₁, hφ₁, h_step_42392⟩ := e.aux_sym_7074 g k M.toAuxStruct209 hC hic hk
  obtain ⟨a₁, ha₁⟩ := (aux_sym_446.2.2.2.1 k (by omega) φ₁.1).1 ⟨φ₁.2, hφ₁⟩
  have h_step_23845 : Θ ≠ 0 := by
    apply ne_zero_of_mvpoly_complex_lem_2 (p := a₁)
    rw [← hΘ]
    apply (h_step_22970 a₁).2.1.2
    have aux_sym_6589 := ((h_step_22970 a₁).1 (u₀ a₁)).2 rfl
    exact ⟨(e.aux_sym_2261 M.ring g k d φ₁ f (u₀ a₁).1 hA aux_sym_6142 (aux_sym_6589.1 φ₁ f ha₁ rfl)).2.2 hic h_step_42392,
      fun i => i.elim0, fun i => i.elim0⟩
  have h_step_52168 : ∀ a, MvPolynomial.eval a Θ ≠ 0 → (u a).1.aux_sym_8606 := by
    intro a h
    have aux_sym_6589 := ((hu a).1 (u a)).2 rfl
    have h0 : ((u a).1, (Fin.elim0 : Fin 0 → ℂ × ℂ)) = u₀ a := ((h_step_22970 a).1 _).1 ⟨aux_sym_6589.1, fun i => i.elim0⟩
    have h1 := (h_step_22970 a).2.1.1 (by rw [hΘ]; exact h)
    rw [← h0] at h1
    exact h1.1
  have h_step_7594 : ∀ i, h_step_10663 i ≠ 0 := by
    intro i
    obtain ⟨φ₂, hφ₂, hcard, hinj⟩ := h_step_23817 g k M.toAuxStruct209 (x i) f hC hic hk (hmono (k + 1) a' (by omega)).2
    obtain ⟨a₂, ha₂⟩ := (aux_sym_446.2.2.2.1 k (by omega) φ₂.1).1 ⟨φ₂.2, hφ₂⟩
    apply ne_zero_of_mvpoly_complex_lem_2 (p := a₂)
    rw [← h_step_9247]
    apply ((hu a₂).2.2 i).2.2
    have aux_sym_6589 := ((hu a₂).1 (u a₂)).2 rfl
    have hφ : φ₂ = φ a₂ := Subtype.ext ha₂
    rw [aux_sym_1515 a₂ _ aux_sym_6589 i, ← hφ]
    exact of_laurent_subalgebra_lem_4 e.fld_1465 hA aux_sym_6142 (aux_sym_6589.1 φ₂ f ha₂ rfl) hcard hinj
  obtain ⟨B, -, hB, -⟩ := (e.aux_sym_4016.2 M.ring g hA).2.2.2
  obtain ⟨Qs, h_step_33900, hQs⟩ := (hsep g k M.toAuxStruct209 hC (by omega)).2 B (range x) hB (finite_range x)
  refine ⟨Θ * Qs * ∏ i, h_step_10663 i,
    mul_ne_zero (mul_ne_zero h_step_23845 h_step_33900) (Finset.prod_ne_zero_iff.2 fun i _ => h_step_7594 i), ?_⟩
  intro a v hQ aux_sym_6589
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hQ
  obtain ⟨⟨h_step_49063, h_step_22712⟩, hQP⟩ := hQ
  obtain rfl := ((hu a).1 v).1 aux_sym_6589
  have hN := (e.aux_sym_2261 M.ring g k d (φ a) f (u a).1 hA aux_sym_6142 (aux_sym_6589.1 (φ a) f rfl rfl)).1
  have h_step_47277 : ∀ i, ((u a).1.F ((u a).2 i).1).Separable := fun i =>
    ((hu a).2.2 i).2.1 (by rw [h_step_9247]; exact hQP i (Finset.mem_univ i))
  have hfst : Function.Injective M.val → Function.Injective fun i => ((u a).2 i).1 := by
    intro hinj i j hij
    simp only [aux_sym_1515 a _ aux_sym_6589] at hij
    exact h_step_42557 hinj (hQs a (φ a) h_step_22712 rfl (Or.inr ⟨i, rfl⟩) (Or.inr ⟨j, rfl⟩) hij)
  refine ⟨fun _ => h_step_47277, ⟨fun h => ⟨hic, ?_⟩, fun h => ⟨hN.2 hic, ?_⟩⟩,
    fun h => ⟨h_step_52168 a h_step_49063, fun i => ⟨mem_univ _, h_step_47277 i, ((hu a).2.2 i).1⟩, hfst h.2⟩⟩
  · intro i j hij
    apply h.2
    rw [aux_sym_6589.2 i, aux_sym_6589.2 j, hij]
  · intro i j hij
    exact hfst h.2 (congrArg Prod.fst hij)

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
