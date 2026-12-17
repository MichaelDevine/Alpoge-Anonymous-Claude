import Proofs.Matrix.MatrixFinrankSubmodule39
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169
import Proofs.IntermediateField.IntermediateFieldPolyMatrix30
import Proofs.Galois.GaloisIntermediateFieldPoly5

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.MatrixSubmoduleNs17
open Matrix aux_sym_6671.LT aux_sym_6671.LT.A aux_sym_6671.L Complex Submodule aux_sym_6671.AuxNs6498.AuxNs6648
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv AuxNs104 finrankDef_2 aux_sym_6058)

section
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V] (β : Module.Basis I ℂ V) {f : V →ₗ[ℂ] V} {χ : I → ℂ} {y : V} {j : I}
theorem co (h : ∀ k, f (β k) = χ k • β k) (y : V) (k : I) : β.repr (f y) k = χ k * β.repr y k := by
  classical
  exact LinearMap.congr_fun (β.ext (f₁ := β.coord k ∘ₗ f) (f₂ := χ k • β.coord k) fun i => by
    by_cases d : i = k <;> simp [h, d]) y
theorem aux_sym_2649 (h : ∀ k, f (β k) = χ k • β k) {l : ℂ} (e : f y = l • y) (d : β.repr y j ≠ 0) : χ j = l :=
  mul_right_cancel₀ d (by rw [← co β h, e]; simp)
theorem aux_sym_357 {N : Submodule ℂ V} (h : ∀ k, k ≠ j → ∃ (f : V →ₗ[ℂ] V) (χ : I → ℂ), (∀ k, f (β k) = χ k • β k) ∧ χ j ≠ χ k ∧ ∀ y ∈ N, f y ∈ N)
    (m : y ∈ N) (d : β.repr y j ≠ 0) : β j ∈ N := by
  classical
  obtain ⟨y, m, d, e⟩ : ∃ y ∈ N, β.repr y j ≠ 0 ∧ ∀ k ∈ Finset.univ.erase j, k ≠ j → β.repr y k = 0 := by
    induction Finset.univ.erase j using Finset.induction with
    | empty => exact ⟨y, m, d, nofun⟩
    | insert i s _ ih =>
      obtain ⟨y, m, d, e⟩ := ih
      obtain rfl | z := eq_or_ne i j
      · exact ⟨y, m, d, (Finset.forall_mem_insert _ _ _).2 ⟨fun a => (a rfl).elim, e⟩⟩
      obtain ⟨f, χ, a, b, c⟩ := h i z
      have t : ∀ k, β.repr (f y - χ i • y) k = (χ k - χ i) * β.repr y k := fun k => by simp [co β a, sub_mul]
      exact ⟨_, sub_mem (c y m) (smul_mem _ (χ i) m), t j ▸ mul_ne_zero (sub_ne_zero.2 b) d, (Finset.forall_mem_insert _ _ _).2
        ⟨fun _ => by rw [t, sub_self, zero_mul], fun k u w => by rw [t, e k u w, mul_zero]⟩⟩
  rw [← β.sum_repr y, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ z => by
    rw [e k (by simp [z]) z, zero_smul]] at m
  exact (smul_mem_iff _ d).1 m
end
variable {D : AuxStruct54} {c : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℂ}
section
variable (h : D.aux_sym_7570 𝔱 c) (a : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0)
include a
theorem aux_eq_zero_lem_615 {y} (u : x ∈ aux_sym_13 𝔱) (w : y ∈ aux_sym_13 𝔱) : B D.L x y = 0 := aux_lem_9387 (V := ⊥) (fun u d w e => by
  rw [← aux_eq_lem_12169, (a u).1 d w e]; exact funext fun _ => Rat.cast_zero) u w
theorem aux_mem_lem_2449 (k : ∀ t ∈ 𝔱, B D.L (A.aux_decl_38 t) x = 0) : x ∈ aux_sym_13 𝔱 := aux_lem_3956.2 fun φ => (a _).2 fun t u => by
  rw [aux_eq_lem_10312, ← alg_hom_eq_of_linear_map_lem_4, ← aux_sym_10566, show ad D.L ℂ (aux_sym_5937 _ t) *ᵥ x = 0 from k t u, neg_eq_zero]; exact funext fun _ => φ.map_zero
include h
open LieAlgebra in
theorem aux_sym_9191 : ∃ (I : Type) (_ : Fintype I) (β : Module.Basis I ℂ (aux_sym_3583 D.n ℂ)) (χ : aux_sym_13 𝔱 → I → ℂ), (∀ t k, B D.L t.1 (β k) = χ t k • β k) ∧
    ∀ j, β j ∈ aux_sym_13 𝔱 ∨ ∀ k, k ≠ j → ∃ t, χ t j ≠ χ t k := by
  classical
  letI := aux_sym_8942 D.L ℂ
  letI := la D.L ℂ
  have := aux_lem_29580 D.L ℂ D.mem
  let H : LieSubalgebra ℂ (aux_sym_3583 D.n ℂ) := { aux_sym_13 𝔱 with lie_mem' := fun u w => (congrArg (· ∈ aux_sym_13 𝔱) (aux_eq_zero_lem_615 a u w)).mpr (zero_mem _) }
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (aux_eq_zero_lem_615 a x.2 y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => aux_mem_lem_2449 a fun t u =>
    (aux_sym_3752 (l := 0) (t := aux_sym_8218 t) (connectedComponentIn_subset _ _ h.1) (aux_injective_lem_170 ((aux_eq_lem_7569 _ _).trans ((aux_eq_zero_lem_615 a (aux_lem_1289.2 h.2.2)
      (aux_sym_8779.2 u)).trans (funext fun _ => rfl))))).2 (aux_eq_zero_lem_615 a (aux_sym_8779.2 u) ((H.mem_normalizer_iff' y).1 m _ (aux_sym_8779.2 u))))
    H.le_normalizer⟩
  have : IsAddTorsionFree (aux_sym_3583 D.n ℂ) := .of_isTorsionFree ℂ _
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (Basis ι H) :=
    ⟨_, inferInstance, (exists_basis_of_base (IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨I, _, β, w, hw⟩ := complex_exists_lem_5 b
  refine ⟨I, inferInstance, β, fun t k => ∑ i, w k i * b.baseSupp i t, hw.aux_sym_7358, fun j => (em (w j = 0)).imp (hw.tor j) fun z k d => ?_⟩
  obtain ⟨i, e⟩ := Function.ne_iff.1 fun e => d (hw.inj j k e z).symm
  obtain ⟨t, u⟩ := eq_of_complex_lem_22 b (Pi.single i 1)
  exact ⟨t, by simpa [u, Pi.single_apply] using e⟩
end
theorem aux_sym_1168 : aux_sym_10087 := fun D c 𝔱 ⟨h, a, _⟩ => by
  obtain ⟨I, _, β, χ, e, s⟩ := aux_sym_9191 h a
  have m : D.aux_decl_364 c ≤ 𝔱 := sInf_le h.2
  have y := aux_lem_1289.2 h.2.2
  refine ⟨⟨h.1, span_eq_bot.2 (by rintro _ ⟨u, d, w, f, rfl⟩; exact (a u).1 (m d) w (m f))⟩, ?_, ?_⟩
  · suffices k : ∀ U U', finrankDef_2 c 𝔱 U → finrankDef_2 c 𝔱 U' → {j | β j ∈ aux_sym_13 U} = {j | β j ∈ aux_sym_13 U'} → U ≤ U' from
      Set.Finite.of_finite_image (f := fun U => {j | β j ∈ aux_sym_13 U}) (Set.toFinite _) fun U u U' u' q =>
        (k U U' u u' q).antisymm (k U' U u' u q.symm)
    refine fun U U' u u' q => u.1.2 U' u'.1.1.2.1 fun w b => ?_
    rw [← neg_mem_iff, ← aux_eq_lem_12914 h.1 b.2, ← aux_lem_1289, aux_eq_lem_7569]
    refine mem_comap.1 (aux_lem_40 β fun j d => mem_comap.2 ((s j).elim (fun z => aux_eq_zero_lem_615 a y z ▸ zero_mem _) fun z => ?_))
    exact e ⟨_, y⟩ j ▸ smul_mem _ _ (q.le (aux_sym_357 β (fun k f => (z k f).elim fun t g => ⟨_, _, e t, g, fun _ => aux_lem_9387
      (fun r r' w w' => aux_eq_lem_12169 (L := D.L) r w ▸ aux_sym_8779.2 (u.2.1 r r' w w')) t.2⟩) (aux_lem_1289.2 (aux_sym_10238 u.1.1.2.2 w b.1)) d))
  obtain ⟨f, f1, f2, aux_sym_2616⟩ := exists_fun_fin_finrank_span_eq ℂ {z : aux_sym_3583 D.n ℂ | (∀ j, IsAlgebraic ℚ (z j)) ∧
    (∀ h ∈ aux_sym_13 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ z = l • z) ∧ ∀ g : aux_sym_5046 D.n ℂ, aux_sym_10576 D.L g → (∀ h ∈ aux_sym_13 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ z = l • z}
  generalize hG : {z : aux_sym_3583 D.n ℂ | _} = G at f f1 f2 aux_sym_2616
  have t : ⊤ ≤ span ℂ G := fun y _ => aux_lem_40 β fun j _ => (s j).elim (fun z => aux_lem_4604.2 (fun u d => subset_span (hG.le
    ⟨fun _ => isAlgebraic_rat ℚ _, fun t b => ⟨0, (aux_eq_zero_lem_615 a b (aux_sym_8779.2 d)).trans (zero_smul _ _).symm⟩,
      fun g _ b => ⟨1, (b _ (aux_sym_8779.2 d)).trans (one_smul _ _).symm⟩⟩)) z) fun z => by
    have l : ∀ y, (∀ t : aux_sym_13 𝔱, B D.L t.1 y = χ t j • y) → ∃ r : ℂ, r • β j = y := fun y b => mem_span_singleton.1
      (aux_lem_40 β fun k d => by_contra fun q => (z k fun o => q (o ▸ mem_span_singleton_self _)).elim fun t g =>
        g (aux_sym_2649 β (e t) (b t) d).symm)
    obtain ⟨y, aux_sym_3129, aux_sym_2778, y2⟩ := aux_sym_3958 (E := algebraicClosure ℚ ℂ) (β.ne_zero j)
    obtain ⟨r, rfl⟩ := l y fun t => by
      have := aux_lem_4604 (V := LinearMap.eqLocus ((B D.L).flip y) ((β.coord j ∘ₗ (B D.L).flip (β j)).smulRight y)).2 (fun u d => by
        have o := e ⟨_, aux_sym_8779.2 d⟩ j
        have := y2 (ad D.L ℂ (A.aux_decl_38 u) - χ ⟨_, aux_sym_8779.2 d⟩ j • 1) (fun i k => sub_mem (complex_mem_lem_72 (fun _ => SubfieldClass.ratCast_mem _ _) i k)
          (mul_mem (mem_algebraicClosure_iff.2 ⟨_, (charpoly_monic _).ne_zero, (ev u).2 ⟨_, β.ne_zero j, o⟩⟩) (by
            by_cases q : i = k <;> simp [one_apply, q]))) (by rw [sub_mulVec, smul_mulVec, one_mulVec]; exact sub_eq_zero.2 o)
        rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, ← complex_eq_lem_416] at this
        simpa [show B D.L (A.aux_decl_38 u) (β j) = _ from o] using this) t.2
      simpa [e] using this
    refine (smul_mem_iff _ (left_ne_zero_of_smul aux_sym_3129)).1 (subset_span (hG.le ⟨fun k => mem_algebraicClosure_iff.1 (aux_sym_2778 k), fun t b =>
      ⟨_, by rw [mulVec_smul, ← complex_eq_lem_416, e ⟨t, b⟩, smul_comm]⟩, fun g g1 g2 => (l (g *ᵥ β j) fun t => ?_).imp fun q o => by
        rw [mulVec_smul, ← o, smul_comm]⟩))
    rw [← mulVec_smul, ← e, complex_eq_lem_416, complex_eq_lem_416, g1.aux_sym_1028, g2 _ t.2]
  subst hG
  refine ⟨(Module.Basis.mk aux_sym_2616 (t.trans f2.ge)).reindex (finCongr (by rw [eq_top_iff.2 t, finrank_top, Module.finrank_fin_fun])),
    fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exacts [(f1 _).1, (f1 _).2]

variable {α β : aux_sym_5046 D.n ℚ} {d d' p m : ℕ}
theorem aux_sym_10118 {n : ℕ} {A : aux_sym_5046 n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B : aux_sym_5046 n ℤ, B.map (Int.castRingHom ℚ) = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast _)⟩
theorem aux_lem_509 (h : ∀ i j, (d * α i j).den = 1) (h' : ∀ i j, (d' * β i j).den = 1) : ∀ i j, ((d * d' : ℕ) * (α * β) i j).den = 1 :=
  let ⟨a, e⟩ := aux_sym_10118.1 h; let ⟨b, e'⟩ := aux_sym_10118.1 h'
  aux_sym_10118.2 ⟨a * b, by rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Nat.cast_mul]⟩
theorem aux_lem_4254 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) := ⟨aux_sym_10576.mul h.1 h'.1, fun y a => by
  change aux_sym_4062 (α * β) *ᵥ y ∈ _
  rw [aux_eq_lem_15563, ← mulVec_mulVec]
  exact h.2 _ (h'.2 y a)⟩
theorem aux_lem_5129 (h : aux_sym_10430 D D d α) (h' : aux_sym_10430 D D d' β) : aux_sym_10430 D D (d * d') (α * β) :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; let ⟨a', b', γ', e', f', g', i'⟩ := h'
  ⟨mul_pos a a', aux_lem_4254 b b', γ' * γ, aux_lem_4254 e' e, by rw [mul_assoc, ← mul_assoc γ, f, one_mul, f'],
    by rw [mul_assoc, ← mul_assoc β, g', one_mul, g], fun k l => ⟨aux_lem_509 (fun k l => (i k l).1) (fun k l => (i' k l).1) k l,
      mul_comm d' d ▸ aux_lem_509 (fun k l => (i' l k).2) (fun k l => (i l k).2) l k⟩⟩
theorem aux_lem_2003 (h : Eqv p m α 1) (h' : Eqv p m β 1) : Eqv p m (α * β) 1 := by
  obtain ⟨⟨k, A, e⟩, k', A', e'⟩ := And.intro h h'
  refine ⟨k + k', (p : ℤ) ^ k' • A + (p : ℤ) ^ k • A' + (m : ℤ) • (A * A'), ?_⟩
  have : AuxNs6498.aux_sym_3395 ((p : ℤ) ^ k' • A + (p : ℤ) ^ k • A' + (m : ℤ) • (A * A')) =
      (p : ℚ) ^ k' • AuxNs6498.aux_sym_3395 A + (p : ℚ) ^ k • AuxNs6498.aux_sym_3395 A' + (m : ℚ) • (AuxNs6498.aux_sym_3395 A * AuxNs6498.aux_sym_3395 A') := by
    ext i j
    simp only [map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_apply]; push_cast; rfl
  rw [this, smul_add, smul_add, smul_smul (m : ℚ) m, ← smul_mul_smul_comm, smul_comm (m : ℚ), smul_comm (m : ℚ), ← e, ← e',
    smul_mul_smul_comm, smul_smul, smul_smul, mul_comm (_ ^ k'), ← pow_add, ← smul_add, ← smul_add]
  congr 1; noncomm_ring
theorem small (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (v : aux_sym_360 p) (pp : p.Prime) {k : ℕ} {A : aux_sym_5046 D.n ℤ} (e : AuxNs6498.aux_sym_3395 A = (p : ℚ) ^ k • α)
    (h : ∀ b, aux_sym_10271.aux_sym_9184 (AuxNs6498.aux_decl_38 α) b → b ∈ v.V ∧ ‖b‖ < 1) {b} (o : aux_sym_10271.aux_sym_9184 (AuxNs6498.aux_decl_38 α) b) : b = 0 := by_contra fun z => by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ, ∀ a, a ∈ T ↔ a ≠ 0 ∧ aux_sym_10271.aux_sym_9184 (AuxNs6498.aux_decl_38 α) a :=
    ⟨((minpoly ℚ α).rootSet_finite ℂ).toFinset.erase 0, fun _ => by simp [aux_sym_10271.aux_lem_29810]⟩
  have w : ∀ σ : LT.A.aux_sym_5908, ∀ a ∈ T, σ a ∈ T := fun σ a m => let ⟨a0, y, aux_sym_3129, u⟩ := (hT a).1 m
    (hT _).2 ⟨(map_ne_zero σ).2 a0, S σ y, aux_ne_zero_lem_852 aux_sym_3129, (Top.U.aux_sym_178 σ y).symm.trans ((congrArg (S σ) u).trans (eq_of_complex_lem_864 _ _ _))⟩
  obtain ⟨q, hq⟩ := eq_of_complex_lem_251 a2 (c := ∏ a ∈ T, a) fun σ => (map_prod σ _ _).trans (Finset.prod_equiv σ.toEquiv
    (fun a => ⟨w σ a, fun m => σ.symm_apply_apply a ▸ w σ.symm _ m⟩) fun _ _ => rfl)
  have d := aux_sym_10271.aux_lem_969 (q := p) (hq ▸ prod_mem fun a m => let ⟨_, y, aux_sym_3129, u⟩ := (hT a).1 m
    ⟨k, aux_sym_10271.aux_lem_6541 (A := A) ⟨y, aux_sym_3129, by
      rw [mul_smul, ← u, ← smul_mulVec]
      exact congrArg (· *ᵥ y) (Matrix.ext fun i j => by simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j))⟩⟩)
    (pp.coprime_iff_not_dvd.2 fun ⟨s, u⟩ => pp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced (Int.natCast_dvd.1
      (aux_sym_10271.aux_lem_319 v.V pp v.lt (by
        rw [show (q.num : ℂ) = p * (s * q) by rw [← mul_assoc, ← Nat.cast_mul, ← u]; exact_mod_cast q.den_mul_eq_num.symm, map_mul]
        exact (mul_le_of_le_one_right' ((v.V.valuation_le_one_iff _).2 (mul_mem (natCast_mem _ s)
          (hq ▸ prod_mem fun a m => (h a ((hT a).1 m).2).1)))).trans_lt v.lt))) ⟨s, u⟩)).symm
  rw [← Rat.coe_int_num_of_den_eq_one d, Rat.cast_intCast] at hq
  have := Finset.prod_induction_nonempty (fun a => a) (‖·‖ < 1) (fun a a' u u' => (norm_mul a a').trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) u u'.le)) ⟨b, (hT b).2 ⟨z, o⟩⟩ fun a m => (h a ((hT a).1 m).2).2
  rw [← hq, norm_intCast] at this
  exact Finset.prod_ne_zero_iff.2 (fun a m => ((hT a).1 m).1)
    (hq.symm.trans (Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))))
theorem aux_sym_303 (h : c ∈ D.X) (g : aux_sym_10576 D.L α) (i : α * β = 1) {l s : ℂ} (x0 : x ≠ 0) (e : AuxNs6498.aux_decl_38 α *ᵥ x = l • x)
    (f : B D.L (aux_sym_135 c) x = s • x) : ‖l‖ = 1 := by_contra fun z => by
  have k : ∀ (y : aux_sym_3583 D.n ℂ) (l' : ℂ), AuxNs6498.aux_decl_38 α *ᵥ y = l' • y → ‖l'‖ = ‖l‖ → x ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ y = 0 := fun y l' e' q => by_contra fun d => by
    have := congrArg (fun M => x ⬝ᵥ M *ᵥ y) (aux_sym_10576.aux_sym_9261 (g := AuxNs6498.aux_decl_38 α) (g' := AuxNs6498.aux_decl_38 β) (Top.U.aux_sym_10518.aux_decl_221 ℂ g)
      ((Top.U.eq_of_matrix_lem_643 _ _).symm.trans (i ▸ Top.U.aux_eq_lem_9661)))
    simp only [← mulVec_mulVec] at this
    rw [dotProduct_mulVec x, vecMul_transpose, e, e', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      mul_eq_right₀ d] at this
    have := congrArg norm this
    rw [norm_mul, q, norm_one] at this
    exact z (by nlinarith [norm_nonneg l])
  have a : x ∈ span ℂ {x, S A.aux_sym_4629 x} ∧ S A.aux_sym_4629 x ∈ span ℂ {x, S A.aux_sym_4629 x} := ⟨subset_span (.inl rfl), subset_span (.inr rfl)⟩
  refine x0 (aux_sym_115 (L := D.L) (J := c) (W := span ℂ {x, S A.aux_sym_4629 x}) (connectedComponentIn_subset _ _ h) (fun w b => ?_) (fun w b => ?_)
    x a.1 fun w b => ?_) <;> obtain ⟨r, r', rfl⟩ := mem_span_pair.1 b
  · rw [map_add, eq_of_complex_lem_864, eq_of_complex_lem_864, aux_eq_lem_9623]
    exact add_mem (smul_mem _ _ a.2) (smul_mem _ _ a.1)
  · rw [map_add, map_smul, map_smul, f, ← aux_eq_lem_7416, ← aux_eq_lem_8101, f, eq_of_complex_lem_864]
    exact add_mem (smul_mem _ _ (smul_mem _ _ a.1)) (smul_mem _ _ (smul_mem _ _ a.2))
  · rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, k x l e rfl, k (S A.aux_sym_4629 x) _
      ((Top.U.aux_sym_178 A.aux_sym_4629 x).symm.trans ((congrArg (S A.aux_sym_4629) e).trans (eq_of_complex_lem_864 _ _ _))) (norm_star l), smul_zero, smul_zero, add_zero]
theorem aux_lem_14137 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) : primeComplexDef_19 := fun D c 𝔱 b => by
  obtain ⟨-, -, e, -, he⟩ := aux_sym_1168 D c 𝔱 b
  have le : span ℂ (aux_sym_135 '' (aux_sym_4713 𝔱 : Set (aux_sym_3583 D.n ℝ))) ≤ aux_sym_13 𝔱 := span_le.2 (Set.image_subset_iff.2 fun _ => aux_lem_1289.2)
  refine ⟨⟨smul_mem _ _ (subset_span ⟨c, b.1.2.2, rfl⟩), fun x l x0 q => ?_⟩, fun p v m h h' δ δ' pp aux_sym_838 c1 c2 t t' => ?_⟩
  · rw [aux_sym_8511, smul_mulVec, ← eq_inv_smul_iff₀ I_ne_zero, smul_smul] at q
    obtain ⟨k, -, u⟩ := aux_sym_7358 (connectedComponentIn_subset _ _ b.1.1) x0 q
    exact ⟨-k, by rw [inv_mul_eq_iff_eq_mul₀ I_ne_zero, ← mul_assoc, I_mul_I] at u; simp [u]⟩
  have k : ∀ {h δ}, aux_sym_2428 𝔱 h → AuxNs104 v 𝔱 m h δ → ∃ (κ : _ → ℤ) (l : _ → ℂ), (∀ i, ad D.L ℂ h *ᵥ e i = (κ i : ℂ) • e i) ∧
      (∀ i, AuxNs6498.aux_decl_38 δ *ᵥ e i = l i • e i) ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ κ i := fun {h δ} c1 t => by
    choose s hs using fun i => (he i).1 h (le c1.1)
    choose κ hκ using fun i => c1.2 _ _ (e.ne_zero i) (hs i)
    choose l hl using fun i => (he i).2 (AuxNs6498.aux_decl_38 δ) (Top.U.aux_sym_10518.aux_decl_221 ℂ t.1.choose_spec.2.1.1) fun w u =>
      aux_lem_4604 (V := LinearMap.eqLocus (AuxNs6498.aux_decl_38 δ).mulVecLin .id).2 (fun a o => (Top.U.aux_sym_2247 δ a).trans (congrArg _ (t.2.1 a o))) u
    exact ⟨κ, l, fun i => hκ i ▸ hs i, hl, fun i => t.2.2.2 _ _ _ (e.ne_zero i) (hκ i ▸ hs i) (hl i)⟩
  obtain ⟨⟨κ, l, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩, κ', l', k1', aux_sym_1630, h_step_43483⟩ := And.intro (k c1 t) (k c2 t')
  have p0 : v.V.valuation p ≠ 0 := (map_ne_zero _).2 (Nat.cast_ne_zero.2 pp.ne_zero)
  have ex : ∀ x : aux_sym_3583 D.n ℂ, x ≠ 0 → ∃ i, e.repr x i ≠ 0 := fun x x0 => Finsupp.ne_iff.1 (e.repr.map_ne_zero_iff.2 x0)
  obtain ⟨⟨⟨j, t1⟩, t2, aux_sym_9222, -⟩, ⟨j', h_step_20771⟩, h_step_41731, h_step_37955, -⟩ := And.intro t t'
  refine ⟨⟨⟨j + j', pow_add p j j' ▸ aux_lem_5129 t1 h_step_20771⟩, fun a o => by rw [← mulVec_mulVec, h_step_41731 a o, t2 a o], aux_lem_2003 aux_sym_9222 h_step_37955,
    fun x r s x0 q q' => ?_⟩, ?_⟩
  · obtain ⟨i, d⟩ := ex x x0
    have a1 := aux_sym_2649 e (f := (ad D.L ℂ (h + h')).mulVecLin) (χ := fun i => (κ i + κ' i : ℤ)) (fun i => by
      rw [mulVecLin_apply, aux_sym_5935, add_mulVec, aux_sym_5336, k1', Int.cast_add, add_smul]) q d
    have a2 := aux_sym_2649 e (f := (AuxNs6498.aux_decl_38 (δ * δ')).mulVecLin) (χ := fun i => l' i * l i) (fun i => by
      rw [mulVecLin_apply, show AuxNs6498.aux_decl_38 (δ * δ') = AuxNs6498.aux_decl_38 δ * AuxNs6498.aux_decl_38 δ' from Top.U.eq_of_matrix_lem_643 _ _, ← mulVec_mulVec, aux_sym_1630, mulVec_smul, aux_sym_5555,
        smul_smul]) q' d
    rw [← a2, ← Int.cast_injective a1, map_mul, aux_sym_3657, h_step_43483, zpow_add₀ p0, mul_comm]
  rintro ⟨m, rfl⟩ rfl
  obtain rfl : κ = κ' := funext fun i => Int.cast_injective (smul_left_injective ℂ (e.ne_zero i) ((aux_sym_5336 i).symm.trans (k1' i)))
  choose s hs using fun i => (he i).1 _ (aux_lem_1289.2 b.1.2.2)
  obtain ⟨⟨-, g, β, -, aux_sym_7635, aux_sym_4725, aux_sym_5959⟩, -, g', β', -, -, h_step_48197, -⟩ := And.intro t1 h_step_20771
  have u := fun i => aux_sym_303 b.1.1 g.1 aux_sym_4725 (e.ne_zero i) (aux_sym_5555 i) (hs i)
  have u' := fun i => aux_sym_303 b.1.1 g'.1 h_step_48197 (e.ne_zero i) (aux_sym_1630 i) (hs i)
  have aux_sym_7933 : ∀ i, l i ≠ 0 := fun i => norm_ne_zero_iff.1 ((u i).trans_ne one_ne_zero)
  have q : ∀ i, AuxNs6498.aux_decl_38 ((3 : ℚ)⁻¹ • (β * (δ' - δ))) *ᵥ e i = ((3 : ℂ)⁻¹ * (l' i / l i - 1)) • e i := fun i => by
    have := congrArg (Top.U.aux_sym_3042 ℂ β *ᵥ ·) (show Top.U.aux_sym_3042 ℂ δ *ᵥ _ = _ from aux_sym_5555 i)
    simp only [mulVec_mulVec, ← Top.U.eq_of_matrix_lem_643, aux_sym_7635, Top.U.aux_eq_lem_9661, one_mulVec, mulVec_smul] at this
    rw [show AuxNs6498.aux_decl_38 ((3 : ℚ)⁻¹ • (β * (δ' - δ))) = (3 : ℂ)⁻¹ • (Top.U.aux_sym_3042 ℂ β * (AuxNs6498.aux_decl_38 δ' - AuxNs6498.aux_decl_38 δ)) from Matrix.ext fun i j => by
      simp [mul_apply, Top.U.aux_sym_3042], smul_mulVec, ← mulVec_mulVec, sub_mulVec, aux_sym_5555, aux_sym_1630, ← sub_smul, mulVec_smul,
      (eq_inv_smul_iff₀ (aux_sym_7933 i)).2 this.symm, smul_smul, smul_smul, mul_assoc, ← div_eq_mul_inv, sub_div, div_self (aux_sym_7933 i)]
  obtain ⟨⟨r, A, eA⟩, ⟨r', A', aux_sym_1064⟩, C, aux_sym_2158⟩ := And.intro aux_sym_9222 (And.intro h_step_37955 (aux_sym_10118.1 fun i j => (aux_sym_5959 j i).2))
  have z := fun i => small a2 v pp (k := j + (r + r')) (A := C * ((m : ℤ) • ((p : ℤ) ^ r • A' - (p : ℤ) ^ r' • A))) (by
    have : AuxNs6498.aux_sym_3395 (C * ((m : ℤ) • ((p : ℤ) ^ r • A' - (p : ℤ) ^ r' • A))) = C.map (Int.castRingHom ℚ) *
        ((3 : ℚ)⁻¹ • ((p : ℚ) ^ r • ((3 * m : ℕ) : ℚ) • AuxNs6498.aux_sym_3395 A' - (p : ℚ) ^ r' • ((3 * m : ℕ) : ℚ) • AuxNs6498.aux_sym_3395 A)) := by
      refine (Matrix.map_mul (f := Int.castRingHom ℚ)).trans (congrArg _ (Matrix.ext fun i j => ?_))
      simp only [map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, eq_intCast]; push_cast; ring
    rw [this, aux_sym_2158, ← eA, ← aux_sym_1064, smul_smul, smul_smul, mul_comm (_ ^ r'), ← smul_sub, sub_sub_sub_cancel_right, smul_smul,
      smul_mul_smul_comm, smul_smul]
    congr 1; push_cast; ring) (fun a ⟨x, x0, o⟩ => by
      obtain ⟨i, d⟩ := ex x x0
      rw [← aux_sym_2649 e (f := mulVecLin _) q o d]
      refine ⟨mul_mem ((v.V.valuation_le_one_iff _).1 ?_) (sub_mem ((v.V.valuation_le_one_iff _).1 ?_) (one_mem _)), ?_⟩
      · rw [map_inv₀]
        exact inv_le_one_of_one_le₀ (not_lt.1 fun w => aux_sym_838 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1
          (Int.natCast_dvd_natCast.1 (aux_sym_10271.aux_lem_319 v.V pp v.lt (by exact_mod_cast w)))))
      · rw [map_div₀, aux_sym_3657, h_step_43483, div_self (zpow_ne_zero _ p0)]
      · have := norm_sub_le (l' i / l i) 1
        rw [norm_div, u, u', norm_one] at this
        rw [norm_mul, norm_inv, Complex.norm_ofNat]; linarith) ⟨_, e.ne_zero i, q i⟩
  have : (AuxNs6498.aux_decl_38 δ).mulVecLin = (AuxNs6498.aux_decl_38 δ').mulVecLin := e.ext fun i => by
    rw [mulVecLin_apply, mulVecLin_apply, aux_sym_5555, aux_sym_1630, (div_eq_one_iff_eq (a := l' i) (aux_sym_7933 i)).1 (by simpa [sub_eq_zero] using z i)]
  exact map_injective Rat.cast_injective (ext_iff_mulVec.2 (LinearMap.congr_fun this))
end aux_sym_6671.aux_sym_3000.MatrixSubmoduleNs17
