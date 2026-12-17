import Proofs.Polynomial.PolyMatrixDet72
import Proofs.Matrix.MatrixFinrankSubmodule45
import Proofs.Matrix.MatrixRingHomSubgroup5
import Proofs.Matrix.MatrixSubgroupComplex13
import Proofs.MvPolynomial.MvpolyPolyMatrix187

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4230
open Matrix Filter Topology aux_sym_6671.L aux_sym_6671.aux_sym_2902
open aux_sym_9078 (aux_sym_5591)
variable {n m k : ℕ} {L : MatrixSumStruct n}

section
variable {R S : Type} [CommRing R] [CommRing S]
theorem aux_eq_lem_10227 (f : R →+* S) (x : aux_sym_3583 n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem aux_eq_lem_2050 (f : R →+* S) (A : aux_sym_9930 m n R) (x : aux_sym_3583 n R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext (f.map_mulVec A x)
theorem aux_lem_1275 {g : aux_sym_5046 n R} (h : ∀ a : aux_sym_3583 n ℤ, g * ad L R (Int.castRingHom R ∘ a) = ad L R (g *ᵥ (Int.castRingHom R ∘ a)) * g) : aux_sym_10576 L g :=
  LinearMap.congr_fun (f := (LinearMap.mulLeft R g).comp (aux_sym_5248 L R)) (g := (LinearMap.mulRight R g).comp ((aux_sym_5248 L R).comp g.mulVecLin))
    ((Pi.basisFun R _).ext fun i => by
      rw [Pi.basisFun_apply, show (Pi.single i 1 : aux_sym_3583 n R) = Int.castRingHom R ∘ Pi.single i 1 from funext fun j => by
        simp [Pi.single_apply]]
      exact h _)
theorem aux_lem_29620 (f : R →+* S) {g : aux_sym_5046 n R} (h : aux_sym_10576 L g) : aux_sym_10576 L (g.map f) := aux_lem_1275 fun a => by
  have := congrArg (·.map f) (h (Int.castRingHom R ∘ a))
  simp only [Matrix.map_mul, aux_eq_lem_10227, aux_eq_lem_2050] at this
  rwa [show f ∘ Int.castRingHom R ∘ a = Int.castRingHom S ∘ a from funext fun _ => map_intCast f _] at this
theorem aux_lem_1673 (f : R →+* S) (i : Function.Injective f) {g : aux_sym_5046 n R} (h : aux_sym_10576 L (g.map f)) : aux_sym_10576 L g := fun x =>
  Matrix.map_injective i (by simpa only [Matrix.map_mul, aux_eq_lem_10227, aux_eq_lem_2050] using h (f ∘ x))
end

theorem aux_eq_lem_7136 (A : aux_sym_9930 m n ℤ) (B : aux_sym_9930 n k ℤ) : aux_sym_3395 (A * B) = aux_sym_3395 A * aux_sym_3395 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_eq_lem_15563 (A : aux_sym_9930 m n ℚ) (B : aux_sym_9930 n k ℚ) : aux_sym_4062 (A * B) = aux_sym_4062 A * aux_sym_4062 B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem aux_sym_9398 {α : aux_sym_5046 n ℚ} (h : α.rank = n) : IsUnit α.det := (isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1
  (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun ℚ).symm))))
theorem aux_lem_16364 (lv : F.aux_sym_3085) : auxDef_8564 := fun D => by
  refine ⟨fun g ⟨⟨w, e⟩, a⟩ y u v => ?_, fun γ g y u e => congrArg Subtype.val (aux_sym_10665.P.aux_decl_202 lv dvd_rfl u ⟨γ, g⟩ e)⟩
  have d := congrArg det (aux_sym_10576.aux_sym_9261 a (e ▸ w.mul_inv))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (det_ne_zero_lem_7 D.mem), ← Int.cast_det] at d
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det g).2 (IsUnit.of_mul_eq_one _ (by exact_mod_cast d))
  have z := aux_lem_1673 (Int.castRingHom ℚ) Int.cast_injective a
  have k : ∀ γ : aux_sym_5527 D.n, aux_sym_10576 D.L γ.1 → ∀ y ∈ D.X, aux_sym_47 γ y ∈ D.X → aux_sym_47 γ '' D.X ⊆ D.X := fun γ a y u v =>
    ((isPreconnected_connectedComponentIn.image _ (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y, u, rfl⟩ (Set.forall_mem_image.2 fun _ t => (aux_lem_29620 (Int.castRingHom ℝ) a).aux_sym_8060 (aux_eq_lem_10532 γ).1
        (connectedComponentIn_subset _ _ t))).trans (connectedComponentIn_eq v).ge
  replace v : aux_sym_47 γ y ∈ D.X := aux_sym_122.aux_eq_lem_9447 γ ▸ v
  exact ⟨γ, AuxStruct23.aux_mem_lem_1826 lv ⟨z, (k γ z y u v).antisymm fun x t => ⟨_, k γ⁻¹ (z.aux_decl_130 γ.mul_inv) _ v ((aux_sym_3653 γ y).symm ▸ u) ⟨x, t, rfl⟩,
    aux_sym_3653 γ⁻¹ x⟩⟩, rfl⟩

variable {ℓ : ℕ} [p : Fact ℓ.Prime] {a b : ℤ} {g g' : aux_sym_9930 m n ℚ_[ℓ]}
abbrev aux_sym_10578 (ℓ : ℕ) [Fact ℓ.Prime] (A : aux_sym_9930 m n ℤ) : aux_sym_9930 m n ℚ_[ℓ] := A.map (Int.castRingHom ℚ_[ℓ])
theorem aux_decl_269 : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 p.out.one_lt
theorem aux_sym_17 (j : ℕ) : 0 < ℓ ^ j := pow_pos p.out.pos j
theorem aux_sym_4569.mono (h : aux_sym_4569 ℓ a g) (l : b ≤ a) : aux_sym_4569 ℓ b g := fun i k => (h i k).trans (zpow_le_zpow_right₀ aux_decl_269.le (neg_le_neg l))
theorem aux_sym_4569.add (h : aux_sym_4569 ℓ a g) (h' : aux_sym_4569 ℓ a g') : aux_sym_4569 ℓ a (g + g') := fun i k =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i k) (h' i k))
theorem aux_sym_4569.aux_sym_191 (h : aux_sym_4569 ℓ a g) : aux_sym_4569 ℓ a (-g) := fun i k => (norm_neg _).trans_le (h i k)
theorem aux_sym_4569.aux_sym_39 {ι : Type} {s : Finset ι} {f : ι → aux_sym_9930 m n ℚ_[ℓ]} (h : ∀ x ∈ s, aux_sym_4569 ℓ a (f x)) : aux_sym_4569 ℓ a (∑ x ∈ s, f x) :=
  Finset.sum_induction f _ (fun _ _ => aux_sym_4569.add) (fun _ _ => norm_zero.trans_le (by positivity)) h
theorem aux_sym_4569.mul {w : aux_sym_9930 n k ℚ_[ℓ]} (h : aux_sym_4569 ℓ a g) (h' : aux_sym_4569 ℓ b w) : aux_sym_4569 ℓ (a + b) (g * w) := fun i k => by
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul, neg_add, zpow_add₀ (one_pos.trans aux_decl_269).ne']
  exact mul_le_mul (h i j) (h' j k) (norm_nonneg _) (by positivity)
theorem aux_sym_4569.smul (h : aux_sym_4569 ℓ a g) (b : ℤ) : aux_sym_4569 ℓ (b + a) ((ℓ : ℚ_[ℓ]) ^ b • g) := fun i k => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_zpow, neg_add, zpow_add₀ (one_pos.trans aux_decl_269).ne']
  exact mul_le_mul_of_nonneg_left (h i k) (by positivity)
theorem aux_lem_28093 (A : aux_sym_9930 m n ℤ) : aux_sym_4569 ℓ 0 (aux_sym_10578 ℓ A) := fun i k => (Padic.norm_int_le_one _).trans_eq (by simp)
theorem aux_lem_8613 {A B : aux_sym_9930 m n ℤ} {j : ℕ} : aux_sym_2711 (ℓ ^ j) A B ↔ aux_sym_4569 ℓ j (aux_sym_10578 ℓ A - aux_sym_10578 ℓ B) := forall₂_congr fun i k => by
  rw [Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd, Matrix.sub_apply, Int.cast_sub]
  rfl
theorem aux_sym_4569.aux_sym_317 {c : ℤ} {g : aux_sym_9930 m n ℚ_[ℓ]} (h : aux_sym_4569 ℓ c g) (x : aux_sym_3583 n ℚ_[ℓ]) : ‖g *ᵥ x‖ ≤ (ℓ : ℝ) ^ (-c) * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
      (norm_mul _ _).trans_le (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) (by positivity))
theorem aux_eq_lem_9905 {A : aux_sym_9930 m n ℤ} {α : aux_sym_9930 m n ℚ} {e : ℕ} (h : aux_sym_3395 A = (ℓ ^ e : ℚ) • α) :
    aux_sym_10578 ℓ A = (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α.map (Rat.castHom ℚ_[ℓ]) := Matrix.ext fun i j => by
  simpa using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun₂ h i j)
theorem aux_sym_3431 : Tendsto (fun j : ℕ => (ℓ : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
  simp only [_root_.zpow_neg, zpow_natCast]
  exact (tendsto_pow_atTop_atTop_of_one_lt (aux_decl_269 (ℓ := ℓ))).inv_tendsto_atTop
theorem tendsto_nhds_lem_298 {x : ℕ → aux_sym_9930 m n ℚ_[ℓ]} (h : ∀ j : ℕ, aux_sym_4569 ℓ j (x j)) : Tendsto x atTop (𝓝 0) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => squeeze_zero_norm (fun j => h j i k) aux_sym_3431
theorem aux_lem_21506 (g : aux_sym_9930 m n ℚ_[ℓ]) : ∀ᶠ c : ℕ in atTop, aux_sym_4569 ℓ (-c) g := eventually_all.2 fun i => eventually_all.2 fun k => by
  simpa only [neg_neg, zpow_natCast] using (tendsto_pow_atTop_atTop_of_one_lt (aux_decl_269 (ℓ := ℓ))).eventually_ge_atTop ‖g i k‖
variable {u u' : ℕ → aux_sym_5046 n ℤ} {h h' : aux_sym_5046 n ℚ_[ℓ]}
theorem aux_lem_30061 (t : AuxNs6770 ℓ u h) (j : ℕ) : aux_sym_4569 ℓ j (h - aux_sym_10578 ℓ (u (ℓ ^ j))) := t j
theorem tendsto_nhds_lem_291 (t : AuxNs6770 ℓ u h) : Tendsto (fun j => aux_sym_10578 ℓ (u (ℓ ^ j))) atTop (𝓝 h) := by
  simpa using (tendsto_nhds_lem_298 (aux_lem_30061 t)).const_sub h
theorem aux_lem_18964 (c : AuxNs6696 u) : ∃! h, AuxNs6770 ℓ u h := by
  have d : ∀ j j' : ℕ, j ≤ j' → aux_sym_4569 ℓ j (aux_sym_10578 ℓ (u (ℓ ^ j')) - aux_sym_10578 ℓ (u (ℓ ^ j))) := fun j j' l =>
    aux_lem_8613.1 (aux_lem_4726 (c _ _ (aux_sym_17 j') (pow_dvd_pow ℓ l)))
  choose h t using fun i k => cauchySeq_tendsto_of_complete (u := fun j => (u (ℓ ^ j) i k : ℚ_[ℓ])) (cauchySeq_of_le_tendsto_0' _
    (fun j j' l => (dist_eq_norm' _ _).trans_le (d j j' l i k)) aux_sym_3431)
  exact existsUnique_of_exists_of_unique ⟨of h, fun j i k => le_of_tendsto ((t i k).sub_const _).norm
    ((eventually_ge_atTop j).mono fun j' l => d j j' l i k)⟩ fun _ _ a b => tendsto_nhds_unique (tendsto_nhds_lem_291 a) (tendsto_nhds_lem_291 b)
theorem aux_eq_lem_7853 : aux_sym_10578 ℓ (1 : aux_sym_5046 n ℤ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem aux_lem_2115 (t : AuxNs6770 ℓ u h) : aux_sym_4569 ℓ 0 h := by
  have := (aux_lem_30061 t 0).add (aux_lem_28093 (u (ℓ ^ 0)))
  rwa [sub_add_cancel] at this
theorem aux_lem_26607 (t : AuxNs6770 ℓ u h) {j : ℕ} (c : aux_sym_2711 (ℓ ^ j) (u (ℓ ^ j)) 1) : aux_sym_4569 ℓ j (h - 1) := by
  have := (aux_lem_30061 t j).add (aux_lem_8613.1 c)
  rwa [sub_add_sub_cancel, aux_eq_lem_7853] at this
theorem aux_lem_17243 (t : AuxNs6770 ℓ u h) (t' : AuxNs6770 ℓ u' h') : AuxNs6770 ℓ (fun N => u' N * u N) (h' * h) := fun j => by
  have := (((aux_lem_30061 t' j).mul (aux_lem_2115 t)).mono (add_zero _).ge).add (((aux_lem_28093 (u' (ℓ ^ j))).mul (aux_lem_30061 t j)).mono (zero_add _).ge)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel, ← Matrix.map_mul] at this
  exact this
theorem aux_eq_lem_283 {v : ℕ → aux_sym_5046 m ℤ} {w : aux_sym_5046 m ℚ_[ℓ]} {A B : aux_sym_9930 m n ℤ} (t : AuxNs6770 ℓ u h) (t' : AuxNs6770 ℓ v w)
    (c : ∀ N, 0 < N → aux_sym_2711 N (v N * A) (B * u N)) : w * aux_sym_10578 ℓ A = aux_sym_10578 ℓ B * h := sub_eq_zero.1 (tendsto_nhds_unique
  (((Continuous.tendsto (f := fun q : aux_sym_5046 m ℚ_[ℓ] × aux_sym_5046 n ℚ_[ℓ] => q.1 * aux_sym_10578 ℓ A - aux_sym_10578 ℓ B * q.2) (by fun_prop) (w, h)).comp
    ((tendsto_nhds_lem_291 t').prodMk_nhds (tendsto_nhds_lem_291 t)))) (tendsto_nhds_lem_298 fun j => by
      have := aux_lem_8613.1 (c _ (aux_sym_17 (ℓ := ℓ) j))
      simp only [Matrix.map_mul] at this
      exact this))
theorem aux_lem_11937 (c : ∀ N, 0 < N → aux_sym_2711 N (u N) 1) : AuxNs6770 ℓ u 1 := fun j => by
  have := aux_lem_8613.1 (aux_lem_4726 (c _ (aux_sym_17 (ℓ := ℓ) j)))
  rw [aux_eq_lem_7853] at this
  exact this

theorem of_ring_hom_complex_lem_8 {ι : Type} {x : ι → ℂ} (x0 : x ≠ 0) {σ : ℂ ≃+* ℂ} (f : ∀ i j, σ (x i / x j) = x i / x j) : aux_sym_5591 x fun i => σ (x i) := by
  obtain ⟨j, (a : x j ≠ 0)⟩ := Function.ne_iff.1 x0
  have b := (map_ne_zero σ).2 a
  exact ⟨σ (x j) / x j, div_ne_zero b a, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← f, map_div₀, div_mul_cancel₀ _ b]⟩
theorem aux_sym_175 (lv : F.aux_sym_3085) (aux_sym_5630 : auxDef_10135) (S : aux_sym_10109) : auxDef_14198 S := fun D ℓ _ y m => by
  classical
  generalize S.C D = C
  have co : ∀ {σ u}, C.AuxNs1714 σ y y u → AuxNs6696 u := fun t => (C.wf _ _ _ _ t).2.2.2.1
  refine ⟨fun σ u t => ⟨aux_lem_18964 (co t), fun u' t' N q => ?_⟩, fun M q => ?_, fun s => ⟨⟨⟨C.aux_sym_7793 ℓ s y, ?_⟩, .refl ℂ, fun _ => 1, fun _ _ => rfl,
    (C.one y m _ _).2 ⟨1, one_mem _, (aux_sym_122.aux_sym_324 y).symm, fun _ _ => aux_sym_6933⟩, aux_lem_11937 fun _ _ => aux_sym_6933⟩, rfl, ?_⟩⟩
  · obtain ⟨w, a, b⟩ := C.inv _ _ _ _ t
    obtain ⟨γ, c, d, e⟩ := (C.one y m _ _).1 (σ.symm_trans_self ▸ C.mul _ _ _ _ _ _ _ a t')
    obtain rfl := (aux_lem_16364 lv D).2 γ c y m d.symm
    have t1 := aux_sym_6724 (e N q) (aux_sym_6933 (A := u N))
    have t2 := aux_sym_6724 (aux_sym_6933 (A := u' N)) (b N q)
    simp only [Units.val_one, one_mul, mul_one, mul_assoc] at t1 t2
    exact aux_lem_30736 (aux_lem_4726 t1) t2
  · have q' : 0 < 3 * M := by omega
    have B := (C.base _ q' (dvd_mul_right 3 M)).1
    refine ⟨insert (C.ζ (3 * M)) (Finset.univ.image fun p : _ × _ => C.θ (3 * M) y p.1 / C.θ (3 * M) y p.2), fun σ f => ?_⟩
    obtain ⟨a, b⟩ := C.ex _ σ q' (dvd_mul_right 3 M) (f _ (Finset.mem_insert_self _ _))
    obtain ⟨y', u, c, d⟩ := a y m
    obtain ⟨γ, i, rfl⟩ := (B.sep y m y' (b _ _ _ c d).2.1).1 (AuxNs165.aux_lem_29024 (of_ring_hom_complex_lem_8 (B.model.ne y m) fun i j =>
      f _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))) (b _ _ _ c d).2.2)
    have e := ((aux_lem_419 D (auxDef_13783 C) _ _ _ _ c).2.2.1 _ (inv_mem (aux_sym_10111 (dvd_mul_right 3 M) i))).1
    rw [aux_sym_3653] at e
    exact ⟨_, e, aux_lem_30736 (co e _ _ q' (dvd_mul_left M 3)) (aux_sym_9260 (dvd_mul_left M 3)
      (by simpa using aux_sym_6724 (((lv D _).1 _).1 (inv_mem i)).2 d))⟩
  · rintro _ _ ⟨σ, u, a, b, c⟩ ⟨σ', u', a', b', c'⟩
    exact ⟨_, _, fun z i => (congrArg σ (a' z i)).trans (a z i), C.mul _ _ _ _ _ _ _ b' b, aux_lem_17243 c' c⟩
  · rintro g ⟨σ, u, a, b, c⟩
    obtain ⟨w, d, e⟩ := C.inv _ _ _ _ b
    obtain ⟨g', f, -⟩ := aux_lem_18964 (ℓ := ℓ) (co d)
    have o := (aux_lem_18964 ((co d).mul (co b))).unique (aux_lem_17243 c f) (aux_lem_11937 e)
    refine ⟨⟨IsUnit.of_mul_eq_one_right _ o, aux_lem_1275 fun x => sub_eq_zero.1 (tendsto_nhds_unique ((Continuous.tendsto
      (f := fun q : aux_sym_5046 D.n ℚ_[ℓ] => q * ad D.L _ (Int.castRingHom _ ∘ x) - ad D.L _ (q *ᵥ (Int.castRingHom _ ∘ x)) * q)
        (by unfold ad; fun_prop) g).comp (tendsto_nhds_lem_291 c)) (tendsto_nhds_lem_298 fun j => by
          have := aux_lem_8613.1 ((C.wf _ _ _ _ b).2.2.2.2 _ (aux_sym_17 (ℓ := ℓ) j) x).1
          simp only [Matrix.map_mul, aux_eq_lem_10227, aux_eq_lem_2050] at this
          exact this))⟩, aux_lem_2115 c,
      ⟨g', ⟨_, _, fun z i => σ.symm_apply_eq.2 (a z i).symm, d, f⟩, o⟩, fun x i => ?_⟩
    obtain ⟨r, A, -, aux_sym_6612, j, -⟩ := aux_lt_lem_566 x x
    have := aux_eq_lem_283 (A := replicateCol (Fin 1) A) (B := replicateCol (Fin 1) A) (aux_lem_11937 (u := fun _ => 1) fun _ _ => aux_sym_6933) c fun N q k _ => by
      rw [Matrix.mul_one]
      refine aux_sym_5630 D C σ y u b A ?_ N k q
      rw [j, show aux_sym_8218 ((r : ℚ) • x) = (r : ℝ) • aux_sym_8218 x from funext fun _ => by simp [aux_sym_8218], mulVec_smul, show _ *ᵥ aux_sym_8218 x = 0 from i, smul_zero]
    have z : (r : ℚ_[ℓ]) • (fun i => (x i : ℚ_[ℓ])) = fun i => (A i : ℚ_[ℓ]) := funext fun k => by
      simpa [aux_sym_7755] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun j k).symm
    refine smul_right_injective _ (Nat.cast_ne_zero.2 aux_sym_6612.ne' : (r : ℚ_[ℓ]) ≠ 0) ?_
    simp only [← mulVec_smul, z]
    rw [Matrix.mul_one] at this
    exact funext fun k => congrFun₂ this k 0

end aux_sym_6671.aux_sym_4230
