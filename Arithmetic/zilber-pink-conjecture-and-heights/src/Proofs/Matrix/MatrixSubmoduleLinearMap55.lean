import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169
import Proofs.MvPolynomial.MvpolyPolyMatrix84
import Proofs.Matrix.MatrixTraceSubmoduleEq14
import Proofs.Matrix.MatrixSubmoduleLinearMapIff13
import Proofs.Matrix.MatrixSubmoduleLinearMap96
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero9

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.AuxNs3592
open Matrix Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_8566 aux_sym_6671.Top.AuxNs5526 Submodule
open AuxNs6498 (finrankDef_2 aux_sym_6058)

theorem aux_sym_8673 (lv : F.aux_sym_3085) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (c2 : F.aux_sym_2246) (sp : aux_sym_2902.auxDef_11408) (ch : AuxStruct23.auxDef_11976) : auxDef_13030 := fun D d α Λ h l a b => by
  obtain ⟨U, c, u1, aux_sym_8753⟩ := (sp D).1
  have := (ch D).2.2.1.completeSpace_coe
  have : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  have : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (aux_sym_5527 D.n) := Units.val_injective.countable
  obtain ⟨⟨γ, g⟩, y, m⟩ := nonempty_interior_of_iUnion_of_closed (f := fun γ : Λ => {x : D.X | aux_sym_4062 (α - aux_sym_5088 γ.1) *ᵥ x.1 = 0})
    (fun γ => isClosed_eq (continuous_const.matrix_mulVec continuous_subtype_val) continuous_const)
    (Set.eq_univ_of_forall fun x => let ⟨γ, g, e⟩ := b x x.2; Set.mem_iUnion.2 ⟨⟨γ, g⟩, show aux_sym_4062 (α - aux_sym_5088 γ) *ᵥ x.1 = 0 by
      rw [show aux_sym_4062 (α - aux_sym_5088 γ) = aux_sym_4062 α - aux_sym_4062 (aux_sym_5088 γ) from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mulVec, aux_sym_122.aux_eq_lem_9447]
      exact sub_eq_zero.2 e⟩)
  obtain ⟨_, s, ⟨O, o, rfl⟩, m⟩ := mem_interior.1 m
  have aux_sym_1524 := (((lv D 3).1 γ).1 (l g)).1
  have k : ∀ x ∈ D.X, x ∈ O → x ∈ aux_sym_4713 ((⊥ : aux_sym_5898 D.n).comap (α - aux_sym_5088 γ).mulVecLin) := fun x p q =>
    comap_iff_of_matrix_lem.2 ((show aux_sym_4062 (α - aux_sym_5088 γ) *ᵥ x = 0 from s (a := ⟨x, p⟩) q) ▸ zero_mem _)
  have i : ∀ x, x ∈ (⊥ : aux_sym_5898 D.n).comap (α - aux_sym_5088 γ).mulVecLin ↔ α *ᵥ x = aux_sym_5088 γ *ᵥ x := fun x => by simp [sub_eq_zero]
  have n := aux_lem_4423 ⟨y.2, fun x p x' q => (i _).2 (by
    rw [aux_sym_10576.aux_sym_1028 h.2.1.1, aux_sym_10576.aux_sym_1028 ((lv D 3).2 γ aux_sym_1524).2.2.1, (i x).1 p, (i x').1 q]), k y y.2 m⟩
  obtain ⟨t, aux_sym_2778, -⟩ := aux_sym_8753 y y.2
  obtain ⟨_, rfl, w⟩ := (aux_sym_5791 D U y t.1).2.2 O {_} o m (Set.finite_singleton _) (fun _ e => ⟨_, _, n, e⟩) fun x p =>
    ⟨_, rfl, p.2.1, sub_mem (k x p.2.1 p.1) (k y y.2 m)⟩
  have e : D.aux_sym_179 U y = D.X := Set.sep_eq_self_iff_mem_true.2 fun x p => sub_mem (aux_sym_8753 x p).2.1 aux_sym_2778
  exact ⟨γ, g, ext_iff_mulVec.2 fun x => (i x).1 (sup_le (((aux_sym_5655 D U y).2 t).2.2 _ _ n w) (fun z p => (i z).2
    ((a z ((u1 z).1 p)).trans ((c2 D U y γ (l g) t (e.symm ▸ aux_sym_1524.2)).2 z p).symm)) (c.sup_eq_top.ge trivial))⟩

theorem aux_sym_209 {n : ℕ} {X H : aux_sym_5046 n ℚ} (h : X * H - H * X = X) : IsNilpotent X := by_contra fun z =>
  Module.Finite.not_linearIndependent_of_infinite _ (End.eigenvectors_linearIndependent'
    (LinearMap.mulRight ℚ H - LinearMap.mulLeft ℚ H) (fun k : ℕ => (k : ℚ)) Nat.cast_injective (X ^ ·) fun k =>
      ⟨End.mem_eigenspace_iff.2 (show X ^ k * H - H * X ^ k = _ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, add_smul, one_smul, pow_succ, ← smul_mul_assoc, ← ih]
          linear_combination (norm := noncomm_ring) X ^ k * h), fun e => z ⟨k, e⟩⟩)
theorem aux_lem_21033 (D : AuxStruct54) {x} (h : IsNilpotent (ad D.L ℚ x)) : ∃ y, ad D.L ℚ x *ᵥ y = x := by_contra fun z => by
  obtain ⟨f, f1, f2⟩ := exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad D.L ℚ x).mulVecLin) z inferInstance
  have d := det_ne_zero_lem_7 (R := ℚ) D.mem
  obtain ⟨w, e⟩ : ∃ w, ∀ y, w ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ y = f y := ⟨(fun i => f (Pi.single i 1)) ᵥ* (aux_sym_9261 D.L ℚ)⁻¹, fun y => by
    rw [← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec, f.pi_apply_eq_sum_univ y]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (congrArg (y i * f ·) (funext fun j => by
      simp [Pi.single_apply, eq_comm]))⟩
  have c : ad D.L ℚ x *ᵥ w = 0 := eq_zero_of_mulVec_eq_zero d (funext fun i => by
    have := aux_eq_lem_8861 (L := D.L) x w (Pi.single i 1)
    rwa [e, show f (ad D.L ℚ x *ᵥ Pi.single i 1) = 0 from f2.le ⟨_, ⟨Pi.single i 1, rfl⟩, rfl⟩, neg_zero, aux_eq_lem_3627,
      single_one_dotProduct] at this)
  have := aux_eq_lem_5927 (L := D.L) x w
  rw [c, aux_eq_zero_lem_1359, eq_comm, sub_eq_zero] at this
  exact f1 (by rw [← e, trace_eq_lem_82, (isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_left this.symm h)).eq_zero])

theorem aux_sym_5283 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (sp : aux_sym_2902.auxDef_11408) : auxDef_4967 := fun D c 𝔱 U b r => by
  have t := r.1
  have aux_sym_1596 := ((aux_sym_5655 D U c).2 t).2.1
  obtain ⟨D₁, φ, inj, hom, la, z⟩ := aux_lem_28615 aux_sym_10256 sp t.1 aux_sym_1596
  have iq := LinearMap.ker_eq_bot.1 (linear_map_eq_of_matrix_lem_2 inj)
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have hr := aux_eq_lem_1586 hom ℝ
  have hq := aux_eq_lem_1586 hom ℚ
  have aux_sym_1384 := aux_eq_lem_6078 la
  have aux_sym_3994 := aux_eq_lem_14906 φ
  rw [← aux_sym_3994] at z hr
  refine ⟨D₁, 𝔱.comap (φ.map Int.cast).mulVecLin, φ, c - φ.map Int.cast *ᵥ D₁.y₀, ?_⟩
  suffices k : ∀ α : Matrix _ _ ℚ, α = φ.map Int.cast → AuxNs64.One D₁ (𝔱.comap α.mulVecLin) ∧ Top.aux_sym_10258 D₁ D α (c - aux_sym_4062 α *ᵥ D₁.y₀) ∧
      D.aux_sym_179 U c = (aux_sym_4062 α *ᵥ · + (c - aux_sym_4062 α *ᵥ D₁.y₀)) '' D₁.X ∧ (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 from
    let ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := k _ rfl
    ⟨⟨aux_sym_5336, b, r⟩, ⟨aux_sym_3994 ▸ aux_sym_5555, inj, la⟩, ⟨(add_sub_cancel _ _).symm, aux_sym_3994 ▸ aux_sym_3657⟩, aux_sym_9236⟩
  intro α eα
  simp only [← eα] at iq hq hr aux_sym_1384 z
  clear eα aux_sym_3994 la hom inj φ
  have aux_sym_1028 : ∀ x x', α *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by rw [mulVec_mulVec, hq, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ c *ᵥ aux_sym_4062 α *ᵥ v = aux_sym_4062 α *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [aux_sym_6328, Matrix.sub_mul, sub_eq_zero, ← hr] at z
    rw [mulVec_mulVec, z, mulVec_mulVec]
  have aux_sym_5652 : ∀ x, x ∈ aux_sym_4713 U ↔ ∃ z, aux_sym_4062 α *ᵥ z = x := fun x => by
    rw [aux_sym_1384, aux_lem_7492]; exact exists_congr fun z => and_iff_right aux_lem_29828
  have aux_sym_1168 : aux_sym_3505 D₁ D ⊤ α D₁.y₀ c := by
    refine ⟨⟨aux_lem_1043 x0, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => aux_sym_1028 x x', by rw [← eq_of_matrix_lem_481, e]⟩⟩
    refine (map_injective_of_injective iq ((aux_sym_1384.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, aux_sym_1028 x x'⟩
    · obtain ⟨v, rfl⟩ := (aux_sym_5652 w).1 c.1
      rw [← neg_mem_iff, ← aux_eq_lem_12914 t.1.1 c.2, e, e, aux_lem_7492]
      exact ⟨_, b ⟨aux_lem_29828, _, rfl⟩, rfl⟩
  have aux_sym_1771 : D.aux_sym_5619 𝔱 = 𝔱 := Submodule.ext fun a => aux_iff_lem_1823.trans
    ((forall₂_congr fun x _ => by rw [aux_eq_lem_10312, neg_eq_zero]).trans (b.2.1 a).symm)
  have h_step_23122 : ∀ y ∈ aux_sym_4713 𝔱, ∀ a ∈ aux_sym_4713 U, y - a ∈ aux_sym_4713 (D.aux_sym_5619 U) → a ∈ aux_sym_4713 𝔱 := fun y p a q o => aux_sym_1771 ▸ aux_iff_lem_1689.2 fun s w => by
    have n := mem_of_submodule_lem_51 (L := D.L) (W := aux_sym_4713 U) (fun x a x' b => aux_sym_7515 (r.2.1 x a x' b)) s w
    refine aux_eq_zero_lem_700 sp t.1 aux_sym_1596 (n a q) (aux_iff_lem_1689.2 fun u m => ?_)
    have := aux_sym_211 (L := D.L) s u (y - a)
    rwa [aux_iff_lem_1689.1 o u m, aux_iff_lem_1689.1 o _ (n u m), mulVec_zero, zero_add, mulVec_sub, aux_iff_lem_1689.1 (aux_sym_1771.symm ▸ p) s w, zero_sub,
      mulVec_neg, zero_eq_neg] at this
  have aux_sym_2778 := h_step_23122 c b.1.2.2 _ ((aux_sym_5652 _).2 ⟨_, rfl⟩) (aux_iff_lem_1689.2 fun u m => by
    obtain ⟨v, rfl⟩ := (aux_sym_5652 u).1 m
    rw [aux_eq_lem_10312, mulVec_mulVec, z, zero_mulVec, neg_zero])
  have tor : (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 := by rw [map_comap_eq, aux_sym_1384, Submodule.map_top]
  have fr := fun V : aux_sym_5898 D₁.n => (equivMapOfInjective _ iq V).finrank_eq
  have r1 : finrankDef_2 D₁.y₀ (𝔱.comap α.mulVecLin) ⊤ := ⟨aux_sym_1168.1, fun _ _ _ _ => trivial, by rw [top_inf_eq, fr, fr, tor, ← aux_sym_1384, r.2.2.1],
    fun x _ n => (aux_lem_21033 D₁ n).elim fun y q => iq ((r.2.2.2 _ (aux_sym_1384.ge ⟨x, trivial, rfl⟩) (aux_sym_209 (H := ad D.L ℚ (α *ᵥ y)) (by
      rw [mulVecLin_apply, ← aux_eq_lem_5927, ← aux_sym_1028, q]))).trans (map_zero _).symm)⟩
  have mem : ∀ x ∈ D₁.X, aux_sym_4062 α *ᵥ x + (c - aux_sym_4062 α *ᵥ D₁.y₀) ∈ D.X := fun x p =>
    (congrArg (· ∈ D.X) (by rw [mulVec_sub]; abel)).mp (aux_sym_10676 _ _ _ _ _ _ aux_sym_1168 x ⟨p, aux_lem_29828⟩)
  refine ⟨⟨⟨⟨x0, fun x p x' q => show α *ᵥ _ ∈ 𝔱 from aux_sym_1028 x x' ▸ b.1.2.1 _ p _ q, comap_iff_of_matrix_lem.2 aux_sym_2778⟩, fun a => ⟨fun p x q =>
    iq ((aux_sym_1028 a x).trans (((b.2.1 _).1 p _ q).trans (map_zero _).symm)), fun p => (b.2.1 _).2 fun s w => ?_⟩,
      fun w _ => mem_iSup_of_mem ⊤ (mem_iSup_of_mem r1 aux_lem_29828)⟩, r1⟩, ⟨hq, ⟨z, Top.U.linear_map_iff_lem_11.2 fun φ ψ =>
        have := aux_lem_33201.1 (sub_mem b.1.2.2 aux_sym_2778); (b.2.1 _).1 (this φ) _ (this ψ)⟩, mem, fun x p y _ => ?_⟩,
    Set.Subset.antisymm (fun x p => ?_) (Set.image_subset_iff.2 fun x p => ⟨mem x p, (aux_sym_5652 _).2 ⟨x - D₁.y₀, funext fun i => by
      simp only [mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring⟩⟩), tor⟩
  · obtain ⟨u, u1, aux_sym_8753⟩ := eq_zero_of_submodule_lem_9 U (fun w => aux_sym_122.aux_sym_5360 t.1) s
    have o : s - u ∈ D.aux_sym_5619 U := aux_iff_lem_1823.2 fun x m => aux_sym_122.aux_sym_5360 t.1 (by
      rw [mulVec_sub, aux_eq_lem_10312]; exact sub_mem (neg_mem (r.2.1 s w x m)) (t.1.2.1 x m u u1)) fun y q => by
        rw [aux_eq_lem_8861, aux_sym_8753 _ (t.1.2.1 x m y q), neg_zero]
    obtain ⟨v, v1, rfl⟩ := tor.ge ⟨u1, aux_iff_lem_1369.1 (h_step_23122 _ (aux_sym_7515 w) _ (aux_sym_7515 u1)
      ((congrArg (· ∈ aux_sym_4713 (D.aux_sym_5619 U)) (funext fun _ => Rat.cast_sub _ _)).mp (aux_sym_7515 o)))⟩
    have := aux_iff_lem_1823.1 o _ (aux_sym_1384.ge ⟨a, trivial, rfl⟩)
    rwa [mulVec_sub, mulVecLin_apply, mulVecLin_apply, ← aux_sym_1028, p v v1, mulVec_zero, sub_zero] at this
  · rw [iq (p.trans (map_zero _).symm), show aux_sym_8218 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  · obtain ⟨Y, a, rfl⟩ := (aux_lem_19315 D U c t.1 x).1 p
    obtain ⟨Y, rfl⟩ := (aux_sym_5652 Y).1 a
    refine ⟨_, exp_mem_lem_9 Y x0, ?_⟩
    have := aux_eq_lem_8174 (V := ⊤) (A := ad D₁.L ℝ Y) (y := D₁.y₀) (α := aux_sym_4062 α) (A' := ad D.L ℝ (aux_sym_4062 α *ᵥ Y)) (y' := c) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by rw [aux_eq_lem_10312, aux_eq_lem_10312 (aux_sym_4062 α *ᵥ Y), mulVec_neg, e])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    exact (funext fun i => by simp only [Pi.sub_apply, Pi.add_apply]; ring).trans this
end aux_sym_6671.aux_sym_3000.AuxNs3592
