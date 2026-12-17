import Proofs.Matrix.MatrixFinrankSubmodule54
import Proofs.Complex.ComplexMod15
import Proofs.Polynomial.PolyMatrixTraceEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165
open Matrix Set aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 MvPolynomial
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (AuxNs823 AuxNs39)
open aux_sym_6671.aux_sym_10665 (aux_sym_364)

section
variable {ι : Type} {x y z : ι → ℂ} {d : ℕ} {σ : ℂ ≃+* ℂ}
theorem aux_lem_7253 (h : aux_sym_5591 x y) : aux_sym_5591 y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem aux_lem_29024 (h : aux_sym_5591 x y) (h' : aux_sym_5591 y z) : aux_sym_5591 x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem aux_lem_3815 (x0 : x ≠ 0) (aux_sym_3129 : y ≠ 0) (h : ∀ i j, x i * y j = x j * y i) : aux_sym_5591 x y := by
  obtain ⟨i, a⟩ := Function.ne_iff.1 x0
  have e : y = (y i / x i) • x := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_comm, ← h, mul_div_cancel_left₀ _ a]
  exact ⟨_, fun b => aux_sym_3129 (by rw [e, b, zero_smul]), e⟩
def aux_sym_8668 (K : Set ℂ) (d : ℕ) (x : ι → ℂ) : Prop :=
  ∃ Q : Finset (ι → ℂ), Q.card ≤ d ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∃ w ∈ Q, aux_sym_5591 (fun i => σ (x i)) w
theorem aux_lem_8405 {s : Set ℂ} (x0 : x ≠ 0) (h : AuxNs823 (Subfield.closure s) d x) : aux_sym_8668 s d x := by
  classical
  obtain ⟨L, _, l, m⟩ := h
  obtain ⟨j, a⟩ := Function.ne_iff.1 x0
  refine ⟨Finset.univ.image fun (φ : L →ₐ[Subfield.closure s] ℂ) i => φ ⟨_, m j i⟩,
    Finset.card_image_le.trans ((AlgHom.card _ L ℂ).le.trans l), fun σ k => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ
      ⟨σ.toRingHom.comp L.val.toRingHom, fun r =>
        (Subfield.closure_le (t := RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ))).2 k r.2⟩),
      (σ (x j))⁻¹, inv_ne_zero ((map_ne_zero σ).2 a), funext fun i => ?_⟩⟩
  exact (map_div₀ σ _ _).trans (div_eq_inv_mul _ _)
variable [Fintype ι]
theorem aux_lem_11204 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (s : Finset ℂ) (x0 : x ≠ 0) {R : Set (ι → ℂ)} (r : R.Countable)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ w ∈ R, aux_sym_5591 (fun i => σ (x i)) w) :
    ∃ d, AuxNs823 (Subfield.closure (s : Set ℂ)) d x ∧ (d : ℕ∞) ≤ R.encard := by
  obtain ⟨-, b, c⟩ := a2 (Subfield.closure (s : Set ℂ)) (Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨d, τ, c1, -, c2, aux_sym_10146⟩ := c ι x x0 fun i j => b _ ((r.image fun w => w j / w i).mono fun _ ⟨σ, k, e⟩ => by
    obtain ⟨_, u, t, t0, rfl⟩ := h σ fun z m => k z (Subfield.subset_closure m)
    exact ⟨_, u, (mul_div_mul_left _ _ t0).trans (e.trans (map_div₀ σ _ _)).symm⟩)
  choose w u k using fun i => h (τ i) fun z m => c1 i z (Subfield.subset_closure m)
  refine ⟨d, c2, ?_⟩
  simpa using encard_le_encard_of_injOn (s := univ) (f := w) (fun i _ => u i)
    fun i _ j _ e => aux_sym_10146 i j (aux_lem_29024 (k i) (aux_lem_7253 (e ▸ k j)))
theorem aux_lem_12162 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) {s : Finset ℂ} (x0 : x ≠ 0) (h : aux_sym_8668 s d x) : AuxNs823 (Subfield.closure (s : Set ℂ)) d x := by
  obtain ⟨Q, q, h⟩ := h
  obtain ⟨e, ⟨L, a, b, c⟩, l⟩ := aux_lem_11204 a2 s x0 Q.countable_toSet h
  rw [encard_coe_eq_coe_finsetCard, Nat.cast_le] at l
  exact ⟨L, a, b.trans (l.trans q), c⟩
theorem aux_lem_117 {T : Type} [Finite T] (H : Submodule ℂ (ι → ℂ)) (w : T → ι → ℂ) (h : ∀ a ∈ H, ∃ t, ∑ i, a i * w t i = 0) :
    ∃ t, ∀ a ∈ H, ∑ i, a i * w t i = 0 :=
  (Subspace.exists_eq_top_of_iUnion_eq_univ (p := fun t => (LinearMap.ker (Fintype.linearCombination ℂ (w t))).comap H.subtype)
    (eq_univ_of_forall fun a => mem_iUnion.2 (h a a.2))).imp fun _ e a u => e.ge (x := ⟨a, u⟩) trivial
end
theorem aux_lem_184 {G : Type} [Group G] {Λ H : Subgroup G} (f : (Λ.subgroupOf H).FiniteIndex) :
    ∃ T : Finset G, (∀ t ∈ T, t ∈ H) ∧ ∀ γ ∈ H, ∃ t ∈ T, ∃ s ∈ Λ, γ = s * t := by
  refine ⟨(finite_range fun a : H ⧸ Λ.subgroupOf H => a.out⁻¹.1).toFinset, fun t u => ?_, fun γ g => ?_⟩
  · obtain ⟨a, rfl⟩ := (Finite.mem_toFinset _).1 u
    exact a.out⁻¹.2
  · obtain ⟨ρ, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf H) ⟨γ, g⟩⁻¹
    exact ⟨_, (Finite.mem_toFinset _).2 ⟨_, congrArg (fun a : H => a⁻¹.1) e⟩, ρ.1.1, ρ.2, by simp⟩
theorem aux_lem_7145 {n : ℕ} {U : aux_sym_5898 n} {X H : ℕ} (h : AuxNs4273 U X) {γ : aux_sym_5527 n} (b : ∀ i j, |γ.1 i j| ≤ H) :
    AuxNs4273 (U.map (aux_sym_5088 γ).mulVecLin) (n * (H * X)) := Submodule.map_le_iff_le_comap.2 (aux_sym_5562.aux_sym_294 h fun a m c =>
  Submodule.subset_span ⟨⟨_, m, rfl⟩, γ.1 *ᵥ a, (aux_sym_122.aux_eq_lem_11509 _ a).symm, fun i => aux_sym_5562.aux_sym_2926 (b i) c⟩)

variable {D : AuxStruct54} {Γ Λ : Subgroup (aux_sym_5527 D.n)} {ι κ : Type} [Fintype ι] [Fintype κ] {u : aux_sym_3583 D.n ℝ → ι → ℂ} {k : ℕ}
  {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (v : aux_sym_6649)
include v
theorem aux_eq_lem_4801 {γ} (g : γ ∈ D.aux_sym_5807 1) {y} (m : y ∈ D.X) : D.aux_decl_364 (aux_sym_47 γ y) = (D.aux_decl_364 y).map (aux_sym_5088 γ).mulVecLin := by
  have := (v.aux_sym_6849 D D _ _ y ((v.lv D 1).2 γ (aux_decl_416 v.lv g)) (aux_lem_18342 m).1).2.2.2.1
  rwa [aux_sym_122.aux_eq_lem_9447] at this
theorem sum_eq_zero_of_submodule_complex_lem (f : aux_sym_929 D 3 Λ) (l : ∀ i, aux_sym_4778 D Λ k fun y => u y i) {y} (m : y ∈ D.X) (H : Submodule ℂ (ι → ℂ))
    (h : ∀ a ∈ H, ∃ γ ∈ D.aux_sym_5807 3, ∑ i, a i * u (aux_sym_47 γ y) i = 0) : ∃ γ ∈ D.aux_sym_5807 3, ∀ a ∈ H, ∑ i, a i * u (aux_sym_47 γ y) i = 0 := by
  obtain ⟨T, t, r⟩ := aux_lem_184 f.2
  obtain ⟨γ, e⟩ := aux_lem_117 H (fun t : T => u (aux_sym_47 t.1 y)) fun a w => by
    obtain ⟨γ, g, e⟩ := h a w
    obtain ⟨β, b, s, c, rfl⟩ := r γ g
    have o := aux_sym_9938 v.lv (t β b) m
    simp only [aux_sym_10662, fun i => l i s c _ o, mul_left_comm (a _), ← Finset.mul_sum] at e
    exact ⟨⟨β, b⟩, (mul_eq_zero.1 e).resolve_left (pow_ne_zero _
      (((v.nu D).2 _ le_rfl).aux_sym_9316 ⟨s, aux_mem_lem_1826 v.lv (aux_decl_416 v.lv (f.1 c))⟩ o))⟩
  exact ⟨_, t _ γ.2, e⟩
variable (aux_sym_10648 : AuxNs6120) (ar : AuxNs326 D.L D.y₀ Γ) (c : AuxNs6671 D Γ k u)
include aux_sym_10648 ar c
theorem aux_sym_4255 (B : D.Base 3 θ 𝒯) : ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∀ p p', AuxNs39 D.X θ σ p p' →
    ∃ γ ∈ D.aux_sym_5807 3, aux_sym_5591 (fun i => σ (u p i)) (u (aux_sym_47 γ p')) := by
  classical
  obtain ⟨-, Λ, le, -, f, -⟩ := (v.aux_sym_9982 D).2 Γ ar
  have l : ∀ i, aux_sym_4778 D Λ k fun y => u y i := fun i γ g => (c.aux_sym_5355 i).2 γ (le g)
  obtain ⟨N, h⟩ := aux_sym_10648 D 3 κ θ 𝒯 three_pos dvd_rfl B Λ k f
  obtain ⟨P, p1, p2⟩ := h ι (fun i y => u y i) fun i => ⟨(c.aux_sym_5355 i).1, l i⟩
  refine ⟨P.support.biUnion fun m => (P.coeff m).coeffs, fun σ fx p p' ⟨m, m', t, _, e⟩ => ?_⟩
  have q : map (eval (θ p')) P = t ^ N • map σ.toRingHom (map (eval (θ p)) P) := MvPolynomial.ext _ _ fun j => by
    rw [coeff_smul, coeff_map, coeff_map, coeff_map, e, aux_eq_lem_10476 (p1 j), map_eval,
      show map σ.toRingHom (P.coeff j) = P.coeff j from MvPolynomial.ext _ _ fun i => (coeff_map _ _ _).trans ?_]
    · rfl
    · by_cases z : (P.coeff j).coeff i = 0
      · rw [z, map_zero]
      · exact fx _ (Finset.mem_biUnion.2 ⟨j, mem_support_iff.2 fun o => z (by simp [o]), coeff_mem_coeffs i z⟩)
  obtain ⟨γ, g, o⟩ := sum_eq_zero_of_submodule_complex_lem v f l m' (LinearMap.ker (Fintype.linearCombination ℂ fun i => σ (u p i))) fun a w => (p2 a p' m').1 (by
    have := (p2 (fun i => σ.symm (a i)) p m).2 ⟨1, one_mem _, σ.injective (by
      simpa [aux_sym_324, Fintype.linearCombination_apply] using w)⟩
    rw [q, smul_eval, show a = σ.toRingHom ∘ fun i => σ.symm (a i) from funext fun i => (σ.apply_symm_apply _).symm,
      ← map_eval, this, map_zero, mul_zero])
  refine ⟨γ, g, aux_lem_3815 (fun z => c.ne p m (funext fun i => (map_eq_zero σ).1 (congrFun z i))) (c.ne _ (aux_sym_9938 v.lv g m'))
    fun i j => sub_eq_zero.1 ?_⟩
  have := o (Pi.single j (σ (u p i)) - Pi.single i (σ (u p j))) (by simp [mul_comm])
  simpa only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using this
theorem aux_lem_6553 (S : aux_sym_10109) : ∃ s : Finset ℂ, ∀ p ∈ D.X, D.sd p = 0 → ∃ d, AuxNs823 (Subfield.closure (s : Set ℂ)) d (u p) := by
  classical
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have t := (v.t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2
  obtain ⟨s, h⟩ := aux_sym_4255 v aux_sym_10648 ar c B
  have : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (aux_sym_5527 D.n) := Units.val_injective.countable
  refine ⟨insert ((S.C D).ζ 3) s, fun p m z => (aux_lem_11204 v.a2 _ (c.ne p m) (((v.aux_sym_1033 D).1.prod countable_univ).image
    fun q : _ × aux_sym_5527 D.n => u (aux_sym_47 q.2 q.1)) fun σ fx => ?_).imp fun _ => And.left⟩
  obtain ⟨p', a, b⟩ := (v.spec S D).aux_sym_7594 σ (fx _ (Finset.mem_insert_self _ _)) p m
  obtain ⟨γ, -, o⟩ := h σ (fun z w => fx z (Finset.mem_insert_of_mem w)) p p' a
  rw [(t p m).2.1, (t p' a.2.1).2.1, z] at b
  exact ⟨_, ⟨(p', γ), ⟨((v.aux_sym_1033 D).2.1 p' a.2.1).2 b, trivial⟩, rfl⟩, o⟩
theorem aux_sym_7594 (ms : auxDef_2683) {S : aux_sym_10109} (aux_sym_822 : aux_sym_7375 S) (s : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ p ∈ D.X, aux_sym_8668 s d (u p) →
    ∃ γ ∈ Γ, AuxNs4273 (D.aux_decl_364 (aux_sym_47 γ p)) ((d + 2) ^ e) := by
  classical
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have t0 := (v.t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2
  have a := aux_sym_862 v B
  obtain ⟨s₁, h⟩ := aux_sym_4255 v aux_sym_10648 ar c B
  obtain ⟨g1, Λ, le, f1, f, -⟩ := (v.aux_sym_9982 D).2 Γ ar
  obtain ⟨R, r1, r2⟩ := aux_lem_184 (Λ := Λ) (H := Γ) ⟨fun z => f1.2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right g1 z)⟩
  obtain ⟨c₁, k₁, aux_sym_822⟩ := v.aux_sym_2364 _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (aux_sym_822 D) (insert ((S.C D).ζ 3) (s ∪ s₁))
  obtain ⟨c₀, PP, c0, re⟩ := v.re D
  choose C aux_sym_2767 using fun P => aux_sym_463.aux_sym_1650 v.aux_sym_2767 (D := D) P c0
  obtain ⟨m, ms⟩ := ms D
  obtain ⟨-, T, t1, t2⟩ := ar
  obtain ⟨H, hH⟩ := ((t1.prod finite_univ).image fun q : _ × Fin D.n × Fin D.n => (q.1⁻¹.1 q.2.1 q.2.2).natAbs).bddAbove
  obtain ⟨e, he⟩ := aux_sym_5562.aux_decl_11 (.C D.n * (.C H * (.C (PP.sup C) * (.C c₁ * (.X * .C R.card) ^ k₁) ^ 2 + .C 2) ^ m))
  refine ⟨e, fun d p i ⟨Q, aux_sym_1323, aux_sym_1492⟩ => ?_⟩
  obtain ⟨N, n1, aux_sym_6544⟩ := aux_sym_822 (d * R.card) p i (aux_lem_12162 v.a2 (B.model.ne p i) ⟨(Q ×ˢ R).image fun w =>
    (S.C D).θ 3 (aux_sym_47 w.2 (Classical.epsilon fun z => z ∈ D.X ∧ aux_sym_5591 w.1 (u z))), Finset.card_image_le.trans
      ((Finset.card_product _ _).le.trans (Nat.mul_le_mul_right _ aux_sym_1323)), fun σ fx => by
    obtain ⟨p', b, -⟩ := (v.spec S D).aux_sym_7594 σ (fx _ (by simp)) p i
    obtain ⟨γ, g, o⟩ := h σ (fun z w => fx z (by simp [w])) p p' b
    obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_1492 σ fun z w => fx z (by simp [w])
    have o' := aux_lem_29024 (aux_lem_7253 aux_sym_2416) o
    obtain ⟨aux_sym_7014, aux_sym_619⟩ := Classical.epsilon_spec (p := fun z => z ∈ D.X ∧ aux_sym_5591 w (u z)) ⟨_, aux_sym_9938 v.lv g b.2.1, o'⟩
    obtain ⟨β, j, _, rfl, y⟩ := c.sep _ aux_sym_7014 _ (aux_sym_9938 v.lv g b.2.1) (aux_lem_29024 (aux_lem_7253 aux_sym_619) o')
    obtain ⟨t, aux_sym_7167, l, aux_sym_4350, rfl⟩ := r2 β j
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product aux_sym_3055 aux_sym_7167), aux_lem_29024 b.2.2
      ((B.sep _ b.2.1 _ (aux_sym_9938 v.lv (g1 (r1 t aux_sym_7167)) aux_sym_7014)).2 ⟨_, mul_mem (inv_mem (f.1 aux_sym_4350)) g,
        ((aux_sym_10662 _ _ _).trans ((congrArg (aux_sym_47 l⁻¹) (y.trans (aux_sym_10662 _ _ _))).trans (aux_sym_3653 _ _))).symm⟩)⟩⟩)
  obtain ⟨δ, g, P, j, r⟩ := re p i
  have o := t0 _ r.1
  have cl := fun S s => ((a.snd v).1 S s).1
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := (o.2.2 N).1 ((o.1.2 ⟨(t0 p i).1.1.1, a.aux_decl_130 (cl _ (t0 p i).1.1.1) g (t0 p i).1.1.2⟩).antisymm
    ((t0 p i).1.2 ⟨o.1.1.1, (congrArg (· ∈ _) (aux_sym_3653 δ p)).mp (a.aux_decl_130 (cl _ o.1.1.1) (inv_mem g) o.1.1.2)⟩) ▸ aux_sym_6544)
  obtain ⟨t, w, y⟩ := t2 δ (aux_decl_416 v.lv g)
  refine ⟨_, y, ?_⟩
  rw [aux_sym_10662, aux_eq_lem_4801 v (by simpa using mul_mem (g1 y) (inv_mem (a.g1 g))) r.1]
  refine aux_sym_5562.mono (aux_lem_7145 (H := H) (ms U _ _ u1 aux_sym_8753.le (aux_sym_2767 P U _ N r (L.aux_lem_4423 u1) aux_sym_10939).1) fun i j =>
    (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 (hH ⟨(t, i, j), ⟨w, trivial⟩, rfl⟩))) (le_trans ?_ (he d))
  have := Finset.le_sup (f := C) j
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  gcongr

end aux_sym_6671.AuxNs165
