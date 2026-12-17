import Proofs.Polynomial.PolyRingHomAlgHom2
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq16
import Proofs.MvPolynomial.MvpolySubgroupComplexIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10271
open MvPolynomial Set
open aux_sym_9078.F hiding aux_sym_223 auxDef_14139 dim aux_sym_3781 auxDef_1201 aux_decl_20
open aux_sym_9078 (aux_sym_5591)
open AuxNs383.aux_sym_5238 (aux_sym_9434 aux_sym_280)
variable {A κ : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} {aux_sym_1043 h_step_11405 : Set A → Prop} {V S : Set A}

abbrev aux_sym_9930 (aux_sym_1043 : Set A → Prop) (V : Set A) : Set A → Prop := Maximal fun S => aux_sym_1043 S ∧ S ⊆ V
theorem aux_lem_6224 (h : 𝓕 ⊆ 𝓕') (c : aux_sym_9078.F.aux_sym_223 X 𝓕 V) : aux_sym_9078.F.aux_sym_223 X 𝓕' V := c.imp fun _ a => ⟨a.1.trans h, a.2⟩
theorem aux_sym_3982 (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') : mvpolyComplexCoeffDef_14 θ K ⊆ mvpolyComplexCoeffDef_14 θ K' :=
  fun _ ⟨k, P, a, b, c⟩ => ⟨k, P, a, fun m => h (b m), c⟩
section
variable (n1 : aux_sym_10678) (n : AuxStruct322 X 𝓕)
include n1 n
theorem aux_sym_5763 {W W'} (a : aux_sym_9078.F.auxDef_14139 X 𝓕 W) (b : aux_sym_9078.F.auxDef_14139 X 𝓕 W') (l : W ⊆ W') (d : aux_sym_9078.F.dim X 𝓕 W' ≤ aux_sym_9078.F.dim X 𝓕 W) : W = W' :=
  by_contra fun e => (((n1 _ _ _ n).2.2.2.2 W a).2 W' b (l.ssubset_of_ne e)).not_ge d
theorem aux_lem_7003 (s : auxDef_10868 X 𝓕 aux_sym_1043) (h : aux_sym_9930 aux_sym_1043 V S) : aux_sym_9078.F.auxDef_1201 X 𝓕 aux_sym_1043 V S := ⟨s.1 S h.1.1, h.1.2, fun W w l u => by
  have a : sInf {m | ∃ T, aux_sym_1043 T ∧ S ⊆ T ∧ aux_sym_9078.F.dim X 𝓕 T = m} ≤ aux_sym_9078.F.dim X 𝓕 S := Nat.sInf_le ⟨S, h.1.1, subset_rfl, rfl⟩
  obtain ⟨T₀, t₀, -⟩ := s.2 W w
  obtain ⟨T, t1, t2, aux_sym_9222⟩ := Nat.sInf_mem (s := {m | ∃ T, aux_sym_1043 T ∧ W ⊆ T ∧ aux_sym_9078.F.dim X 𝓕 T = m}) ⟨_, T₀, t₀.1, t₀.2, rfl⟩
  have : aux_sym_9078.F.dim X 𝓕 W < aux_sym_9078.F.dim X 𝓕 T := not_le.1 fun d => l.2 (h.2 ⟨aux_sym_5763 n1 n w (s.1 T t1) t2 d ▸ t1, u⟩ l.1)
  unfold aux_sym_9078.F.aux_sym_3781
  omega⟩
theorem aux_lem_17793 (s : ∀ S, aux_sym_1043 S → aux_sym_9078.F.auxDef_14139 X 𝓕 S) (h : aux_sym_1043 S) (l : S ⊆ V) : ∃ Q, aux_sym_9930 aux_sym_1043 V Q ∧ S ⊆ Q := by
  have aux_sym_2926 : BddAbove (aux_sym_9078.F.dim X 𝓕 '' {T | (aux_sym_1043 T ∧ T ⊆ V) ∧ S ⊆ T}) :=
    ⟨aux_sym_9078.F.dim X 𝓕 X, forall_mem_image.2 fun T t => (n1 _ _ _ n).2.2.2.1 _ _ (aux_sym_9434.1 (s T t.1.1).1).1⟩
  obtain ⟨Q, ⟨a, b⟩, e⟩ := Nat.sSup_mem ⟨_, mem_image_of_mem _ (show S ∈ {T | (aux_sym_1043 T ∧ T ⊆ V) ∧ S ⊆ T} from ⟨⟨h, l⟩, subset_rfl⟩)⟩ aux_sym_2926
  exact ⟨Q, ⟨a, fun T t u => (aux_sym_5763 n1 n (s Q a.1) (s T t.1) u ((le_csSup aux_sym_2926 ⟨T, ⟨t, b.trans u⟩, rfl⟩).trans e.ge)).ge⟩, b⟩
theorem of_i_union_lem (s : ∀ S, aux_sym_1043 S → aux_sym_9078.F.auxDef_14139 X 𝓕 S) {𝒞 : Set (Set A)} (f : 𝒞.Finite) (c : ∀ Y ∈ 𝒞, aux_sym_9078.F.aux_sym_223 X 𝓕 Y ∧ Y ⊆ V)
    (h : ∀ Y ∈ 𝒞, {S | aux_sym_9930 aux_sym_1043 Y S}.Finite) (u : ∀ S, aux_sym_1043 S → S ⊆ V → S ⊆ ⋃₀ 𝒞) : {S | aux_sym_9930 aux_sym_1043 V S}.Finite :=
  (f.biUnion h).subset fun S a =>
    let ⟨Y, y, l⟩ := ((n1 _ _ _ n).2.2.1 𝒞 f fun Y y => (c Y y).1).2 S (s S a.1.1) (u S a.1.1 a.1.2)
    mem_biUnion y ⟨⟨a.1.1, l⟩, fun _ t => a.2 ⟨t.1, t.2.trans (c Y y).2⟩⟩
theorem aux_lem_14026 (s : ∀ S, aux_sym_1043 S → aux_sym_9078.F.auxDef_14139 X 𝓕 S) (v : aux_sym_9078.F.aux_sym_223 X 𝓕 V)
    (h : ∀ Y, aux_sym_9078.F.auxDef_14139 X 𝓕 Y → Y ⊆ V → {S | aux_sym_9930 aux_sym_1043 Y S}.Finite) : {S | aux_sym_9930 aux_sym_1043 V S}.Finite :=
  of_i_union_lem n1 n s ((n1 _ _ _ n).2.1 V v).1 (fun _ y => ⟨y.1.1.1, y.1.2⟩) (fun Y y => h Y y.1.1 y.1.2)
    fun _ _ l => l.trans ((n1 _ _ _ n).2.1 V v).2.le
variable {G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} (c : aux_sym_280 a Λ X 𝓕 𝓕') (s : ∀ S, aux_sym_1043 S → aux_sym_9078.F.auxDef_14139 X 𝓕 S)
  (s2 : ∀ S', h_step_11405 S' ↔ ∃ S, aux_sym_1043 S ∧ S' = aux_decl_279 a ⊤ S)
include c s s2
theorem aux_lem_8199 (n' : AuxStruct322 X 𝓕') (s1 : ∀ S, aux_sym_1043 S → ∀ γ, aux_sym_1043 (a γ '' S))
    (h : ∀ V, aux_sym_9078.F.auxDef_14139 X 𝓕' V → {S | aux_sym_9930 h_step_11405 V S}.Finite) (V₀) (v₀ : aux_sym_9078.F.auxDef_14139 X 𝓕 V₀) : {S | aux_sym_9930 aux_sym_1043 V₀ S}.Finite := by
  by_contra aux_sym_8494
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | aux_sym_9078.F.auxDef_14139 X 𝓕 V ∧ ¬ {S | aux_sym_9930 aux_sym_1043 V S}.Finite} ⟨V₀, v₀, aux_sym_8494⟩ fun _ u => u.1.1
  choose! f f1 f2 using fun S' => (s2 S').1
  have i := (n1 _ _ _ n).1
  have aux_sym_9323 := fun {W} (w : aux_sym_9078.F.auxDef_14139 X 𝓕 W) => AuxNs383.aux_sym_5238.aux_sym_11011 c.act (aux_sym_9434.1 w.1).1
  refine hV (of_i_union_lem n1 n s (((h _ (c.aux_sym_60 v)).biUnion fun S' u => (c.aux_sym_6762 _ (s _ (f1 S' u.1.1)).1).1).image (V ∩ ·)) ?_ ?_ ?_)
  · rintro _ ⟨T, t, rfl⟩
    obtain ⟨S', u, γ, -, rfl⟩ := mem_iUnion₂.1 t
    exact ⟨i _ _ v.1 (s _ (s1 _ (f1 S' u.1.1) γ)).1, inter_subset_left⟩
  · rintro _ ⟨T, t, rfl⟩
    obtain ⟨S', u, γ, -, rfl⟩ := mem_iUnion₂.1 t
    have w := s1 _ (f1 S' u.1.1) γ
    refine aux_lem_14026 n1 n s (i _ _ v.1 (s _ w).1) fun Y y l => by_contra fun z => hV ?_
    have l' := (m ⟨y, z⟩ (l.trans inter_subset_left)).trans (l.trans inter_subset_right)
    have := c.strict n.wf v.1 (s _ w) l' (fun _ ⟨x, x1, aux_sym_9368⟩ => u.1.2 ((f2 S' u.1.1).ge ⟨γ, trivial, x, x1, aux_sym_9368.symm⟩))
    exact (finite_singleton _).subset fun S b => (b.1.2.trans l').antisymm (b.2 ⟨w, this⟩ (b.1.2.trans l'))
  · intro S b l x u
    obtain ⟨Q, q, l'⟩ := aux_lem_17793 n1 n' (aux_sym_1043 := h_step_11405) (fun S' t => (f2 S' t).symm ▸ c.aux_sym_60 (s _ (f1 S' t))) ((s2 _).2 ⟨S, b, rfl⟩)
      (AuxNs383.aux_sym_5238.aux_lem_3310 l)
    obtain ⟨γ, -, y, aux_sym_2778, y2⟩ := (f2 Q q.1.1).le (l' (aux_sym_9323 (s S b) u))
    exact ⟨_, ⟨_, mem_biUnion q ⟨γ, trivial, rfl⟩, rfl⟩, l u, y, aux_sym_2778, y2.symm⟩
theorem aux_lem_31763 (h : ∀ V, aux_sym_9078.F.auxDef_14139 X 𝓕 V → {S | aux_sym_9930 aux_sym_1043 V S}.Finite) (v : aux_sym_9078.F.aux_sym_223 X 𝓕' V) : {S | aux_sym_9930 h_step_11405 V S}.Finite :=
  ((aux_lem_14026 n1 n s ((c.cl V).1 v).1 fun Y y _ => h Y y).image (aux_decl_279 a ⊤)).subset fun S' b => by
    obtain ⟨S, u, rfl⟩ := (s2 S').1 b.1.1
    obtain ⟨Q, q, l⟩ := aux_lem_17793 n1 n s u ((AuxNs383.aux_sym_5238.aux_sym_11011 c.act (aux_sym_9434.1 (s S u).1).1).trans b.1.2)
    exact ⟨Q, q, (b.2 ⟨(s2 _).2 ⟨Q, q.1.1, rfl⟩, (AuxNs383.aux_sym_5238.aux_lem_3310 q.1.2).trans ((c.cl V).1 v).2.le⟩ (AuxNs383.aux_sym_5238.aux_lem_3310 l)).antisymm
      (AuxNs383.aux_sym_5238.aux_lem_3310 l)⟩
end

theorem aux_sym_4440 (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ, (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ ((k + 1 + 1 : ℕ) : ℝ)⁻¹ → d ≤ D := by
  refine ⟨⌈C⌉₊ ^ (k + 1 + 1) * (c + 1), fun d h => ?_⟩
  obtain rfl | d0 := d.eq_zero_or_pos
  · exact Nat.zero_le _
  have := pow_le_pow_left₀ d.cast_nonneg (h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))) (k + 1 + 1)
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) (by omega)] at this
  have t : d ^ (k + 1 + 1) ≤ ⌈C⌉₊ ^ (k + 1 + 1) * (c * d ^ k + 1) := by exact_mod_cast this
  have p := pow_pos d0 k
  refine le_of_mul_le_mul_right (((pow_succ' d k).ge.trans (Nat.pow_le_pow_right d0 (Nat.le_succ _))).trans (t.trans ?_)) p
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)
variable {θ : A → κ → ℂ} {p q : A} {σ : ℂ ≃+* ℂ}
theorem aux_lem_7253 {x y : κ → ℂ} (h : aux_sym_5591 x y) : aux_sym_5591 y x :=
  let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem aux_lem_29024 {x y z : κ → ℂ} (h : aux_sym_5591 x y) (h' : aux_sym_5591 y z) : aux_sym_5591 x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem of_complex_lem_412 {E d} {x y : κ → ℂ} (h : AuxNs823 E d x) (e : aux_sym_5591 x y) : AuxNs823 E d y := by
  obtain ⟨s, a, rfl⟩ := e
  exact h.imp fun L b => ⟨b.1, b.2.1, fun i j => (congrArg (· ∈ L) (mul_div_mul_left (x j) (x i) a)).mpr (b.2.2 i j)⟩
theorem aux_lem_30461 {c₀} (h : θ p c₀ ≠ 0) : aux_sym_5591 (θ p) (aux_sym_138 θ c₀ p) := ⟨_, inv_ne_zero h, funext fun _ => div_eq_inv_mul _ _⟩
theorem eval_iff_of_mvpoly_complex_lem {x y : κ → ℂ} (e : aux_sym_5591 x y) {P : MvPolynomial κ ℂ} {k} (h : P.IsHomogeneous k) : eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, a, rfl⟩ := e
  rw [aux_sym_4804.aux_lem_5346 h, mul_eq_zero, or_iff_right (pow_ne_zero _ a)]
theorem aux_lem_23711 (h : AuxNs39 X θ σ p q) : AuxNs39 X θ σ.symm q p := by
  obtain ⟨a, b, s, c, e⟩ := h
  exact ⟨b, a, aux_lem_7253 ⟨σ.symm s, (map_ne_zero _).2 c, funext fun i => by simp [e]⟩⟩
theorem eval_iff_of_mvpoly_complex_lem_6 (h : AuxNs39 X θ σ p q) {P : MvPolynomial κ ℂ} {k} (a : P.IsHomogeneous k) :
    eval (θ q) (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  rw [eval_iff_of_mvpoly_complex_lem h.2.2 (a.map _), ← σ.map_eq_zero_iff (x := eval (θ p) P)]
  exact Eq.congr_left (map_eval σ.toRingHom (θ p) P).symm
theorem aux_mem_lem_1895 (h : AuxNs39 X θ σ p q) {x y} (h' : AuxNs39 X θ σ x y) (m : x ∈ aux_decl_367 X θ aux_sym_4014 p) : y ∈ aux_decl_367 X θ aux_sym_4014 q := ⟨h'.2.1, by
  rintro _ ⟨k, P, a, b, rfl⟩ z
  exact (eval_iff_of_mvpoly_complex_lem_6 (aux_lem_23711 h') a).1 (m.2 _ ⟨k, _, a.map _, fun μ => by
    rw [coeff_map]
    exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (b μ)).algHom σ.symm.toRingHom.toRatAlgHom), rfl⟩
    ((eval_iff_of_mvpoly_complex_lem_6 (aux_lem_23711 h) a).2 z))⟩
theorem aux_sym_124 {E : Subfield ℂ} (h : aux_sym_9078.F.aux_sym_223 X (mvpolyComplexCoeffDef_14 θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) {t : Fin w → ℂ}
    (ht : ∀ i, t i ∈ E) : aux_sym_9078.F.aux_sym_223 X (mvpolyComplexCoeffDef_14 θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  refine aux_sym_9434.2 ⟨fun _ a => (aux_sym_9434.1 h).1 a.1, fun x a b => ?_⟩
  by_cases v : x ∈ V
  · obtain ⟨i, e⟩ := not_forall.1 fun e => b ⟨v, e⟩
    refine ⟨_, ⟨1, MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _),
      fun m => ?_, rfl⟩, by simpa [sub_eq_zero] using e, fun y u => by simp [u.2 i]⟩
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
    refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
    all_goals first | exact E.one_mem | exact E.zero_mem
  · exact ((aux_sym_9434.1 h).2 x a v).imp fun f u => ⟨u.1, u.2.1, fun y z => u.2.2 y z.1⟩
end aux_sym_6671.aux_sym_10271
