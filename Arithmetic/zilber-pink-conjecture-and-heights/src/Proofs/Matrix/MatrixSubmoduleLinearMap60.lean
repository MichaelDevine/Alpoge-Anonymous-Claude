import Proofs.Matrix.MatrixLinearMapLocalRingMem6
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
variable {K : Type} [Field K] {S S' S'' : Set ℤ} {h y v : aux_sym_3583 n K}

variable (H h) in
def aux_sym_9184 (S : Set ℤ) : Submodule K (aux_sym_3583 n K) := .span K {v | ∃ j ∈ S, ad H.L K h *ᵥ v = (j : K) • v}
theorem aux_lem_15961 {j} (a : j ∈ S) (b : ad H.L K h *ᵥ v = (j : K) • v) : v ∈ aux_sym_9184 H h S := Submodule.subset_span ⟨j, a, b⟩
theorem aux_sym_8785 {W : Submodule K (aux_sym_3583 n K)} (e : ∀ j ∈ S, ∀ v, ad H.L K h *ᵥ v = (j : K) • v → v ∈ W) : aux_sym_9184 H h S ≤ W :=
  Submodule.span_le.2 fun v ⟨j, a, b⟩ => e j a v b
theorem aux_lem_9123 (e : S ⊆ S') : aux_sym_9184 H h S ≤ aux_sym_9184 H h S' := Submodule.span_mono fun _ ⟨j, a, b⟩ => ⟨j, e a, b⟩
theorem aux_lem_4537 {M : Type} [AddCommGroup M] [Module K M] (f : aux_sym_3583 n K →ₗ[K] aux_sym_3583 n K →ₗ[K] M) {W : Submodule K M}
    (e : ∀ i ∈ S, ∀ j ∈ S', ∀ y v, ad H.L K h *ᵥ y = (i : K) • y → ad H.L K h *ᵥ v = (j : K) • v → f y v ∈ W)
    (hy : y ∈ aux_sym_9184 H h S) (aux_sym_6589 : v ∈ aux_sym_9184 H h S') : f y v ∈ W :=
  aux_sym_8785 (W := W.comap (f.flip v)) (fun i a y b => aux_sym_8785 (W := W.comap (f y)) (fun j c v d => e i a j c y v b d) aux_sym_6589) hy
theorem aux_lem_2303 (e : ∀ i ∈ S, ∀ j ∈ S', i + j ∈ S'') (hy : y ∈ aux_sym_9184 H h S) (aux_sym_6589 : v ∈ aux_sym_9184 H h S') : ad H.L K y *ᵥ v ∈ aux_sym_9184 H h S'' :=
  aux_lem_4537 (mulVecBilin K K ∘ₗ aux_sym_5248 H.L K) (fun i a j b y v c d => aux_lem_15961 (e i a j b) (by
    have := congrArg (· *ᵥ v) (aux_eq_lem_5927 (L := H.L) h y)
    simp only [c, aux_sym_8511, smul_mulVec, sub_mulVec, ← mulVec_mulVec, d, mulVec_smul] at this
    show ad H.L K h *ᵥ ad H.L K y *ᵥ v = _ • ad H.L K y *ᵥ v
    rw [Int.cast_add, add_smul, this, sub_add_cancel])) hy aux_sym_6589
variable [CharZero K]
theorem aux_eq_zero_lem_109 (e : ∀ i ∈ S, ∀ j ∈ S', i + j ≠ 0) (hy : y ∈ aux_sym_9184 H h S) (aux_sym_6589 : v ∈ aux_sym_9184 H h S') : y ⬝ᵥ aux_sym_9261 H.L K *ᵥ v = 0 :=
  (toLinearMap₂'_apply' _ y v).symm.trans (aux_lem_4537 (toLinearMap₂' K (aux_sym_9261 H.L K)) (W := ⊥) (fun i a j b y v c d => by
    have := aux_eq_lem_8861 (L := H.L) h y v
    rw [c, d, mulVec_smul, smul_dotProduct, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul, ← Int.cast_add] at this
    exact (toLinearMap₂'_apply' _ y v).trans ((smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 (e i a j b)))) hy aux_sym_6589)
theorem aux_le_lem_8000 : ∃ N : ℕ, ∀ S, aux_sym_9184 H h S ≤ aux_sym_9184 H h (S ∩ Set.Ioo (-N) N) := by
  obtain ⟨N, hN⟩ := (((Module.End.finite_hasEigenvalue (toLin' (ad H.L K h))).preimage (Int.cast_injective (α := K)).injOn).image Int.natAbs).bddAbove
  refine ⟨N + 1, fun S => aux_sym_8785 fun j a v b => (em (v = 0)).elim (fun e => e ▸ zero_mem _) fun e => ?_⟩
  have := hN ⟨j, Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 b, e⟩, rfl⟩
  exact aux_lem_15961 ⟨a, by push_cast; omega, by push_cast; omega⟩ b
theorem aux_sym_8465.aux_sym_209 (γ : aux_sym_8465 H K) (t : ∀ v, v ∈ aux_sym_9184 H h Set.univ) :
    ∃ k ∈ G H ⊤ (⊤ : Subring K), ∃ ν, ad H.L K (k *ᵥ h) = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : K) := by
  obtain ⟨N, hN⟩ := aux_le_lem_8000 (H := H) (h := h)
  have lo : ∀ v, v ∈ aux_sym_9184 H h (Set.Ici (-N)) := fun v => aux_lem_9123 (fun _ a => a.2.1.le) (hN _ (t v))
  have hi : ∀ j : ℤ, N ≤ j → ∀ v ∈ aux_sym_9184 H h (Set.Ici j), v = 0 := fun j a v b =>
    aux_sym_8785 (W := ⊥) (fun _ c _ _ => (c.2.2.not_ge (a.trans c.1)).elim) (hN _ b)
  have up : ∀ {z j v}, z ∈ aux_sym_9184 H h (Set.Ici 1) → v ∈ aux_sym_9184 H h (Set.Ici j) → ad H.L K z *ᵥ v ∈ aux_sym_9184 H h (Set.Ici (j + 1)) :=
    aux_lem_2303 fun i a e b => by rw [Set.mem_Ici] at *; omega
  have aux_sym_1545 : ∀ z ∈ aux_sym_9184 H h (Set.Ici 1), IsNilpotent (ad H.L K z) := fun z a => ⟨N + N, Matrix.ext_of_mulVec_single fun b => by
    have : ∀ m : ℕ, ad H.L K z ^ m *ᵥ Pi.single b 1 ∈ aux_sym_9184 H h (Set.Ici (-N + m)) := fun m => by
      induction m with
      | zero => simpa using lo _
      | succ m ih => rw [pow_succ', ← mulVec_mulVec, Nat.cast_succ, ← add_assoc]; exact up a ih
    rw [zero_mulVec]; exact hi _ (by push_cast; omega) _ (this _)⟩
  have sp : ∀ (j : ℤ) v, ∃ p ∈ aux_sym_9184 H h (Set.Ici j), ∃ q ∈ aux_sym_9184 H h (Set.Iio j), p + q = v := fun j v => Submodule.mem_sup.1
    (aux_sym_8785 (fun i _ v b => (le_or_gt j i).elim (fun c => Submodule.mem_sup_left (aux_lem_15961 (S := Set.Ici j) c b))
      fun c => Submodule.mem_sup_right (aux_lem_15961 (S := Set.Iio j) c b)) (t v))
  have st : ∀ (j : ℤ), ∀ v ∈ aux_sym_9184 H h (Set.Ici j), ad H.L K h *ᵥ v - (j : K) • v ∈ aux_sym_9184 H h (Set.Ici (j + 1)) := fun j v a => by
    have := aux_sym_8785 (W := (aux_sym_9184 H h (Set.Ici (j + 1))).comap (ad H.L K h - (j : K) • 1).mulVecLin) (fun i b v c => by
      rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, c, ← sub_smul]
      exact (eq_or_lt_of_le (Set.mem_Ici.1 b)).elim (fun e => by simp [e]) fun e =>
        Submodule.smul_mem _ _ (aux_lem_15961 (Set.mem_Ici.2 (Int.add_one_le_of_lt e)) c)) a
    rwa [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec] at this
  obtain ⟨h0, d, hd, c0, d1, -⟩ := γ.aux_decl_305
  have r := aux_sym_10.aux_sym_6287 (Λ := ⊤) γ.aux_sym_8325
  obtain ⟨y, aux_sym_2778, y2⟩ := γ.mem_of_submodule_lem_72 r aux_sym_1545 (P := aux_sym_9184 H h (Set.Ici 0)) (fun v a => by
    obtain ⟨p, p1, q, aux_sym_1323, rfl⟩ := sp 0 v
    rwa [mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.aux_sym_9261) (a₁ := q) (a₂ := 0) (funext fun b => by
      obtain ⟨s, s1, z, aux_sym_7014, e⟩ := sp 1 (Pi.single b 1)
      have := a s s1
      rw [mulVec_add, dotProduct_add, aux_eq_zero_lem_109 (fun i c j f => by have : 1 ≤ i := c; have : 0 ≤ j := f; omega) s1 p1, zero_add] at this
      rw [mulVec_zero, ← single_one_dotProduct b (_ *ᵥ _), ← e, add_dotProduct, this,
        aux_eq_zero_lem_109 (fun i c j f => by have : i < 1 := c; have : j < 0 := f; omega) aux_sym_7014 aux_sym_1323, zero_add, Pi.zero_apply]), add_zero]) c0
  obtain ⟨u, u1, aux_sym_8753⟩ := γ.aux_sym_4255 (Λ := ⊤) (ν := 1) hd c0 (fun a f => d1 a (aux_ne_zero_lem_181 f)) fun a f => aux_sym_2778 a fun b => f ⟨trivial, b⟩
  obtain ⟨u', -, aux_sym_10939, u4⟩ := γ.aux_lem_11867 u1
  have m := (γ.aux_sym_2245.1 u1).1
  have aux_sym_6806 : ∀ v, ad H.L K y *ᵥ v = 0 → u *ᵥ v ∈ submoduleDef_96 H K {0} := fun v a b c => (d1 b c).mul_right_eq_zero.1 (by
    rw [← mulVec_diagonal, ← hd, ← aux_sym_8753, ← m.aux_sym_1028, a, mulVec_zero, Pi.zero_apply])
  have s1 : ∀ v ∈ aux_sym_9184 H h (Set.Ici 1), (ad H.L K y).mulVecLin v ∈ aux_sym_9184 H h (Set.Ici 1) := fun v =>
    aux_lem_2303 (fun i a e b => by rw [Set.mem_Ici] at *; omega) y2
  obtain ⟨⟨z, aux_sym_7014⟩, aux_sym_619⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H.L K y).mulVecLin.restrict s1)).2
    fun v a => Subtype.ext (by
      rw [← one_mulVec v.1, ← u4, ← mulVec_mulVec, γ.aux_eq_zero_lem_24 (aux_sym_6806 v.1 (congrArg Subtype.val a)) (aux_sym_5946 m aux_sym_10939 (aux_sym_1545 _ v.2)), mulVec_zero]; rfl))
    ⟨ad H.L K y *ᵥ h, by rw [aux_eq_lem_10312]; simpa using st 0 y y2⟩
  have c1 := aux_sym_6806 (h - z) (by rw [mulVec_sub, sub_eq_zero]; exact (congrArg Subtype.val aux_sym_619).symm)
  obtain ⟨s, hs⟩ := γ.aux_sym_8325.aux_eq_lem_10311 c1
  have q : ∀ (i : ℕ) (j : ℤ), N ≤ j + i → ∀ v ∈ aux_sym_9184 H h (Set.Ici j), ∀ a, (u *ᵥ v) a ≠ 0 → ∃ e : ℤ, j ≤ e ∧ (fun k => (H.wt a k : K)) ⬝ᵥ s = e := fun i => by
    induction i with
    | zero => exact fun j a v b c e => (e (by simp [hi j (by simpa using a) v b])).elim
    | succ i ih =>
      refine fun j a v b c e => (em _).elim (fun f => ⟨j, le_rfl, f⟩) fun f =>
        (ih (j + 1) (by push_cast at a; omega) _ (sub_mem (st j v b) (up aux_sym_7014 b)) c ?_).imp fun _ p => ⟨by omega, p.2⟩
      rw [sub_right_comm, ← sub_mulVec, ← aux_sym_6328, mulVec_sub, m.aux_sym_1028, hs, aux_sym_92, mulVec_smul, Pi.sub_apply, mulVec_diagonal, Pi.smul_apply,
        smul_eq_mul, ← sub_mul]
      exact mul_ne_zero (sub_ne_zero.2 f) e
  choose b hb using γ.aux_sym_8325.base.1
  choose ν _ hν using fun k => q (N + N) (-N) (by push_cast; omega) _ (lo (u' *ᵥ Pi.single (b k) 1)) (b k) (by simp [mulVec_mulVec, aux_sym_10939, -mulVec_single])
  have e : ∀ a, (fun k => (H.wt a k : K)) ⬝ᵥ s = (H.wt a ⬝ᵥ ν : ℤ) := fun a => by simp [dotProduct, ← hν, hb, Pi.single_apply]
  simp only [aux_sym_92, e] at hs q
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := γ.aux_sym_4255 (Λ := ⊤) (ν := ν) (y := u *ᵥ h) hs c1 (fun a f => (Int.cast_ne_zero.2 f.2.ne').isUnit) fun a f => by
    rw [← mulVec_sub, sub_sub_cancel]
    exact by_contra fun p => let ⟨_, p1, p2⟩ := q N 1 (by omega) z aux_sym_7014 a p; f ⟨trivial, p1.trans_eq (Int.cast_injective p2).symm⟩
  exact ⟨_, mul_mem (aux_lem_27901 aux_sym_3055) (aux_lem_27901 u1), ν, by rw [← mulVec_mulVec, aux_sym_2416, hs]⟩
theorem aux_lem_11731 : subringISupDef := fun n l H σ => ⟨1, one_pos, fun _ K _ _ h t => by
  obtain ⟨c, -, -, hc⟩ := σ.aux_sym_5889
  have γ := hc c le_rfl K (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  rw [aux_sym_8422 γ.two]
  exact γ.aux_sym_209 fun v => (iSup_le fun j v a => aux_lem_15961 (Set.mem_univ j) (Module.End.mem_eigenspace_iff.1 a) : _ ≤ aux_sym_9184 H h _)
    (t.ge Submodule.mem_top)⟩

end aux_sym_6671.aux_sym_5566
