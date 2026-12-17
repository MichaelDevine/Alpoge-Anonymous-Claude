import Proofs.Matrix.MatrixSubmoduleLinearMap88
import Proofs.Complex.ComplexMod19
import Proofs.NumberField.NumberFieldPlacePolyNeZero3
import Proofs.NumberField.NumberFieldMatrixDetEq22

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4354
open Matrix NumberField aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_10278.U aux_sym_6671.aux_sym_6529 aux_sym_6671.aux_sym_6529.aux_sym_7990 aux_sym_6671.aux_sym_6529.aux_sym_5268 Submodule
open aux_sym_2962.AuxNs4467 (aux_mem_lem_1004)
open E.AuxNs2752 (aux_eq_lem_2242 aux_sym_3892)
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 aux_sym_11009)
open NormedSpace (exp)
open scoped N.aux_sym_10325

variable {D' D E : AuxStruct54} {K' K : Type} [Field K'] [Field K] [NumberField K'] [NumberField K] {ρ' : K' →+* aux_sym_5046 D'.n ℚ} {ρ : K →+* aux_sym_5046 D.n ℚ}
  {ω : K →+* aux_sym_5046 E.n ℚ} {j : K' →+* K} {α : Matrix (Fin D.n) (Fin D'.n) ℚ} {ι : Matrix (Fin E.n) (Fin D'.n) ℚ} {N X N' X' : ℕ}
  {β : aux_sym_5046 D'.n ℚ} {g : aux_sym_5046 E.n ℚ}
theorem aux_lem_8621 (b : aux_sym_8415 D' E ι N X) (i : D'.AuxNs199 D' β) (d : matrixDef_334 N' β) : aux_sym_8415 D' E (ι * β) (N * N') X :=
  ⟨aux_lem_296 b.1 d, (rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 (aux_sym_303.1 i.1))).trans b.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, b.2.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y m => by
    change aux_sym_4062 (ι * β) *ᵥ y ∈ _
    rw [aux_eq_lem_15563, ← mulVec_mulVec]; exact b.2.2.2.1 _ (i.2.2.2 y m), b.2.2.2.2.1, b.2.2.2.2.2.trans (span_mono fun _ ⟨w, x, c, e⟩ =>
      ⟨w, β⁻¹ *ᵥ x, c, by rw [mulVec_mulVec _ (ι * β), Matrix.mul_assoc, aux_decl_695 i, Matrix.mul_one, e]⟩)⟩
theorem aux_sym_5084 (b : aux_sym_8415 D' E ι N X) (x : aux_sym_1042 ι g β) (m : aux_sym_1372 β ∈ aux_sym_11009 D') : aux_sym_1372 g ∈ aux_sym_11009 E := by
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_lem_12049 (P := fun h => ∃ k ∈ aux_sym_11009 E, ∀ v, k *ᵥ aux_sym_4062 ι *ᵥ v = aux_sym_4062 ι *ᵥ h *ᵥ v) ⟨1, aux_mem_lem_1225, by simp⟩
    (fun h u ⟨k, p, q⟩ => ⟨_, aux_mem_lem_2090 p (exp_mem_lem_11 (aux_sym_4062 ι *ᵥ u)), fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← exp_eq_of_matrix_lem (aux_eq_lem_15140 b.2.2.1 u), q]⟩) _ m
  refine (congrArg (· ∈ aux_sym_11009 E) (show k = aux_sym_4062 g from aux_sym_3042 fun v => (aux_lem_31391 (U := ⊤) (W := LinearMap.eqLocus k.mulVecLin (aux_sym_4062 g).mulVecLin)).2 (fun v _ =>
    gen b (P := ((LinearMap.eqLocus k.mulVecLin (aux_sym_4062 g).mulVecLin).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _))
      (fun w c u => ?_) v) aux_lem_29828)).mp aux_sym_5336
  change k *ᵥ aux_sym_8218 _ = aux_sym_4062 g *ᵥ aux_sym_8218 _
  rw [eq_of_matrix_lem_481, x.aux_sym_192 c, ← eq_of_matrix_lem_481 w, ← eq_of_matrix_lem_481 w, mulVec_mulVec, ← aux_eq_lem_1224 aux_sym_5336 (aux_sym_2907 c), ← mulVec_mulVec, ← eq_of_matrix_lem_481 ι, aux_sym_5555, ← eq_of_matrix_lem_481 ι, ← eq_of_matrix_lem_481 β]
  rfl
theorem aux_lem_7323 (w : auxDef_4082) (z : auxDef_961) (n : ℕ) : ∃ c, ∀ (D' E : AuxStruct54) ι X W y, AuxNs149 n W D' → AuxNs149 n W E → aux_sym_8415 D' E ι 1 X → aux_sym_6671.W.aux_sym_5458 D' W y →
    aux_sym_6671.W.aux_sym_5458 E (W ^ c) (aux_sym_816 ι y) := by
  obtain ⟨c, p⟩ := aux_eq_zero_lem_1149 w z n
  obtain ⟨d, q⟩ := aux_eq_zero_lem_1834 w z n
  refine ⟨(n + c + 1) * d, fun D' E ι X W y o' o b s => ?_⟩
  obtain ⟨S, s1, s2, aux_sym_7098⟩ := p D' W y (aux_sym_3395 1) o' s (aux_lem_10051 (M := 3) (one_mem _)).1 (aux_lem_9774 (aux_lem_11501 _) (one_le_two.trans o.2.2.2))
    (by simp [aux_sym_816, aux_sym_3395])
  obtain ⟨A, rfl⟩ := aux_lem_10846 b.1
  have m := b.2.2.2.1 y s.1.1
  rw [pow_mul]
  refine q E _ _ ((aux_sym_4062 (aux_sym_7081 A)).mulVecLin '' S) (o.mono (Nat.le_self_pow (by omega) W)) m ?_ ?_ ((span_image (aux_sym_4062 (aux_sym_7081 A)).mulVecLin).ge (mem_map_of_mem aux_sym_7098))
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨⟨u, rfl⟩, t⟩ := s1 h
    refine ⟨⟨A *ᵥ u, (aux_eq_lem_7753 A u).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm))⟩, ?_⟩
    rw [← aux_eq_lem_9594] at t ⊢
    refine (le_mul_of_one_le_left (aux_le_lem_9115 m _) (Nat.one_le_cast.2 (aux_sym_10535 o'.2.1))).trans ((aux_eq_lem_12066 o'.2.1 o.2.1 b y _).trans_le ?_)
    rw [Nat.cast_pow]
    exact (aux_lem_2302 o.aux_sym_105 (aux_le_lem_5953 o.1 o.aux_sym_105) t (aux_le_lem_9115 s.1.1 _)).trans (aux_sym_5684 o.aux_sym_105 (Nat.le_succ _))
  · rintro _ ⟨a, h, rfl⟩ _ ⟨a', h', rfl⟩
    exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (aux_eq_lem_15140 b.2.2.1 a).symm).trans ((mulVec_mulVec _ _ _).symm.trans
      ((congrArg _ ((s2 a h).2 a' h')).trans (mulVec_zero _))))
variable (ω ι) in
def AuxStruct291 : Prop := Set.range aux_sym_7755 = (span ℤ {v | ∃ (b : 𝓞 K) (x : aux_sym_3583 D'.n ℤ), v = ω b *ᵥ ι *ᵥ aux_sym_7755 x} : Set (aux_sym_3583 E.n ℚ))
theorem aux_lem_5728 (r : Set.range ω = auxDef_2239 E) (l : AuxStruct291 ω ι) (x : aux_sym_1042 ι g β) {q : ℕ} (d : ∀ i k, (β i k).den ∣ q) : ∀ i k, (g i k).den ∣ q :=
  aux_sym_5846 (fun x => l.le ⟨x, rfl⟩) (by
    rintro _ ⟨b, u, rfl⟩
    obtain ⟨y, e⟩ := aux_sym_3308 d u
    rw [x.aux_sym_192 (r.le ⟨_, rfl⟩), ← mulVec_smul, ← mulVec_smul]
    exact l.ge (subset_span ⟨b, y, congrArg (_ *ᵥ ι *ᵥ ·) e.symm⟩))
theorem aux_lem_19737 (r : Set.range ω = auxDef_2239 E) (l : AuxStruct291 ω ι) (x : aux_sym_1042 ι g β) (d : matrixDef_334 N β) : matrixDef_334 N g :=
  d.imp fun _ k => ⟨k.1, k.2.1, aux_lem_5728 r l x k.2.2⟩
variable (s : auxDef_194 D') (r' : Set.range ρ' = auxDef_2239 D')
include s r'
theorem aux_sym_490 (r : Set.range ρ = auxDef_2239 D) (b : aux_sym_8415 D' D α N X) (h : ∀ x, α * ρ' x = ρ (j x) * α) : aux_sym_7419 ρ' ρ j α :=
  ⟨aux_sym_332.1 b.2.1, h, fun _ p => gen b fun w c x => by obtain ⟨f, rfl⟩ := r.ge c; exact p f x, fun t p =>
    let ⟨_, k⟩ := aux_sym_7990.ext s (s := t) fun w c => by obtain ⟨f, rfl⟩ := r'.ge c; exact p f
    (k D α N X b).imp fun _ q => ⟨q.1, fun f => q.2.1 _ (r.le ⟨f, rfl⟩)⟩⟩
theorem aux_eq_lem_10066 (r : Set.range ρ = auxDef_2239 D) (b : aux_sym_8415 D' D α N X) : ∃ j : K' →+* K, ∀ x, α * ρ' x = ρ (j x) * α :=
  have : Nonempty (Fin D'.n) := ⟨⟨0, aux_sym_10535 s⟩⟩
  aux_sym_240 (v := 1) (fun z => one_ne_zero (aux_sym_332.1 b.2.1 (z.trans (mulVec_zero α).symm))) fun x => by
    obtain ⟨w, c, e⟩ := aux_eq_lem_13612 s b (r'.le ⟨x, rfl⟩)
    obtain ⟨f, rfl⟩ := r.ge c
    exact ⟨f, e⟩
variable (q : Set.range ω = auxDef_2239 E) (b : aux_sym_8415 D' E ι N X) (h : ∀ x, ι * ρ' x = ω (j x) * ι)
include q b h
theorem aux_sym_36 (r : Set.range ρ = auxDef_2239 D) (a : aux_sym_8415 D' D α N' X') (k : ∀ x, α * ρ' x = ρ (j x) * α) :
    ∃ η, E.AuxNs199 D η ∧ η * ι = α ∧ ∀ f, η * ω f = ρ f * η := by
  have B := aux_sym_490 s r' q b h
  obtain ⟨η, e1, e2, rfl, aux_sym_755⟩ := aux_decl_786 B (aux_sym_490 s r' r a k)
  have c : ∀ f, ω f ∈ auxDef_2239 E := fun f => q.le ⟨f, rfl⟩
  have c' : ∀ f, ρ f ∈ auxDef_2239 D := fun f => r.le ⟨f, rfl⟩
  have m : ∀ x, η * ad E.L ℚ x = ad D.L ℚ (η *ᵥ x) * η := B.gen (LinearMap.eqLocus (mulLinearMap ℚ η ∘ₗ aux_sym_5248 E.L ℚ)
    ((mulLinearMap ℚ).flip η ∘ₗ aux_sym_5248 D.L ℚ ∘ₗ η.mulVecLin)) fun f u => show η * ad E.L ℚ _ = ad D.L ℚ (η *ᵥ _) * η by
      rw [aux_eq_lem_2242 (aux_sym_3892.2 (c f)), mulVec_mulVec _ η, aux_sym_755, ← mulVec_mulVec, aux_eq_lem_2242 (aux_sym_3892.2 (c' f)), ← Matrix.mul_assoc, aux_sym_755,
        Matrix.mul_assoc, Matrix.mul_assoc, mulVec_mulVec]
      refine congrArg _ (B.ext fun g => ?_)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (ω g), ← c g, Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc η, aux_sym_755, Matrix.mul_assoc,
        ← Matrix.mul_assoc η, a.2.2.1, ← Matrix.mul_assoc, c' g, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc η, aux_sym_755,
        Matrix.mul_assoc]
  refine ⟨η, ⟨aux_sym_332.2 e1, by simpa using e2, m, fun x p => ?_⟩, rfl, aux_sym_755⟩
  obtain ⟨v, -, rfl, -⟩ := aux_sym_2787 (b.2.2.2.1 _ aux_mem_lem_1004) p
  refine (congrArg (· ∈ D.X) (exp_eq_of_matrix_lem (aux_eq_lem_15140 m v) _)).mpr (exp_mem_lem_9 _ ?_)
  exact (congrArg (· ∈ D.X) ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) (aux_eq_lem_15563 η ι).symm))).mpr (a.2.2.2.1 _ aux_mem_lem_1004)
theorem aux_sym_7063 (i : D'.AuxNs199 D' β) (d : matrixDef_334 N' β) (c : ∀ w ∈ auxDef_2239 D', w * β = β * w) : ∃ g, E.AuxNs199 E g ∧ aux_sym_1042 ι g β :=
  (aux_sym_36 s r' q b h q (aux_lem_8621 b i d) fun x => by rw [Matrix.mul_assoc, ← c _ (r'.le ⟨x, rfl⟩), ← Matrix.mul_assoc, h, Matrix.mul_assoc]).imp
    fun g p => ⟨p.1, p.2.1, fun w m => by obtain ⟨f, rfl⟩ := q.ge m; exact (p.2.2 f).symm⟩
theorem aux_sym_5190 (l : AuxStruct291 ω ι) {M : ℕ} (m0 : 0 < M) (d : 3 ∣ M) : ∀ γ' ∈ D'.aux_sym_5807 M, ∃ γ ∈ E.aux_sym_5807 M, aux_sym_3395 γ * ι = ι * aux_sym_3395 γ' := fun γ m => by
  obtain ⟨i, B, e⟩ := aux_lem_10051 m
  obtain ⟨g, g1, g2⟩ := aux_sym_7063 s r' q b h i (aux_lem_11501 _) (aux_eq_lem_8355 d m)
  obtain ⟨g', -, aux_sym_8244⟩ := aux_sym_7063 s r' q b h (aux_lem_10051 (inv_mem m)).1 (aux_lem_11501 _) (aux_eq_lem_8355 d (inv_mem m))
  have z : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨γ₁, p, rfl⟩ := aux_eq_lem_12177 (M := M) g1.2.2 (aux_sym_1042.eq b (g2.mul aux_sym_8244) .aux_sym_62 (aux_eq_lem_12538 γ).1) (aux_lem_19737 q l aux_sym_8244 (aux_lem_11501 _))
    (aux_lem_19737 q l ((g2.aux_sym_60 .aux_sym_62).smul (M : ℚ)⁻¹) (by rw [e, add_sub_cancel_left, inv_smul_smul₀ z]; exact aux_lem_11501 B))
    (by rw [smul_inv_smul₀ z, add_sub_cancel])
  exact ⟨γ₁, p, g2.1⟩
theorem aux_decl_55 (l : AuxStruct291 ω ι) {t' l' t} {B : ℕ} (e : t * ι = ι * t') (f : aux_sym_10258 D' B t' l') : ∃ l, aux_sym_10258 E B t l ∧ l * ι = ι * l' := by
  obtain ⟨β, ⟨i, m, d⟩, f⟩ := f
  obtain ⟨g, g1, g2⟩ := aux_sym_7063 s r' q b h i d (aux_eq_lem_5959 m)
  have u : g * t * g⁻¹ * g = g * t := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 (aux_decl_695 g1), Matrix.mul_one]
  refine ⟨_, ⟨g, ⟨g1, aux_sym_5084 b g2 m, aux_lem_19737 q l g2 d⟩, u⟩, ?_⟩
  rw [← Matrix.mul_one l', ← aux_decl_695 i, ← Matrix.mul_assoc l', f, ← Matrix.mul_assoc ι, ← Matrix.mul_assoc ι, ← g2.1, Matrix.mul_assoc g ι,
    ← e, ← Matrix.mul_assoc g t]
  conv_rhs => rw [← u, Matrix.mul_assoc _ g, g2.1, Matrix.mul_assoc, Matrix.mul_assoc ι, aux_decl_695 i, Matrix.mul_one]
omit s r' q b h
theorem aux_sym_111 (w : auxDef_4082) (z : auxDef_961) (aux_sym_1254 : complexDef_533) : aux_sym_10278.auxDef_14276 := fun n => by
  classical
  obtain ⟨c, sp⟩ := aux_lem_7323 w z n
  refine ⟨((n + 1) * n + 1) * (c + 1), fun D D' X l s s' k' => ?_⟩
  by_cases ne : ¬ ∃ α N, aux_sym_8415 D' D α N X
  · exact ⟨∅, 1, 1, Nat.zero_le _, one_pos, Nat.one_le_pow _ _ (by omega), one_pos, (aux_sym_10535 s).trans_le l,
      fun α N b => (ne ⟨α, N, b⟩).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨α₀, N₀, b₀⟩ := not_not.1 ne
  have l' : D'.n ≤ D.n := b₀.2.1.ge.trans (rank_le_height _)
  obtain ⟨K, _, _, _, ρ, r, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_sym_4696 s
  obtain ⟨K', _, _, -, ρ', r', aux_sym_4183, -⟩ := aux_sym_4696 s'
  have : Nonempty (Fin D'.n) := ⟨⟨0, aux_sym_10535 s'⟩⟩
  have aux_sym_1850 := Function.leftInverse_invFun ρ'.injective
  choose E ι Y ω e1 _ e2 aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197 using fun j : K' →+* K => E.AuxNs2752.aux_decl_21 s' (j ∘ Function.invFun ρ')
    (by rw [← ρ'.map_one, Function.comp, aux_sym_1850, map_one]) fun a p a' p' => by
      obtain ⟨x, rfl⟩ := r'.ge p
      obtain ⟨x', rfl⟩ := r'.ge p'
      simp only [← map_add, ← map_mul, Function.comp, aux_sym_1850 _, and_self]
  replace aux_sym_6595 : ∀ j x, ι j * ρ' x = ω j (j x) * ι j := fun j x => by simpa only [Function.comp, aux_sym_1850 _] using aux_sym_6595 j _ (r'.le ⟨x, rfl⟩)
  obtain ⟨_, cd⟩ := aux_lem_28350 K' K
  have aux_sym_8270 : ∀ {a : ℤ}, |a| ≤ X → a.natAbs ≤ X + 2 := fun p => by rw [Int.abs_eq_natAbs] at p; omega
  have up : ∀ {W a b : ℕ}, a ≤ b → (W + 2) ^ a ≤ (W + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have u1 : ∀ W a : ℕ, W + 2 ≤ (W + 2) ^ (a + 1) := fun W a => Nat.le_self_pow (by omega) _
  have aux_sym_8753 : ∀ W : ℕ, (W + 2) ^ ((n + 1) * n + 1) ≤ (W + 2) ^ (((n + 1) * n + 1) * (c + 1)) := fun W => up (Nat.le_mul_of_pos_right _ c.succ_pos)
  refine ⟨(Finset.univ.filter fun j => (E j).n = D.n).image fun j => ⟨E j, ι j⟩, (aux_sym_9261 D.L ℤ).det.natAbs, D.n / D'.n,
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (cd.trans (aux_sym_4183.trans (l'.trans l)))), Int.natAbs_pos.2 aux_sym_3657,
    (aux_sym_8270 b₀.2.2.2.2.1).trans ((u1 _ _).trans (aux_sym_8753 X)), Nat.div_pos l' (aux_sym_10535 s'), (Nat.div_le_self _ _).trans l, fun α N b d => ?_, fun p m => ?_⟩
  · obtain ⟨j, hj⟩ := aux_eq_lem_10066 s' r' r b
    obtain ⟨η, i, rfl, t⟩ := aux_sym_36 s' r' (aux_sym_755 j) (e2 j) (aux_sym_6595 j) r b hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, i.2.1⟩), η, i, rfl, aux_sym_5846 (fun x => (aux_sym_8197 j).le ⟨x, rfl⟩) ?_⟩
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, e⟩ := aux_sym_3308 d x
    obtain ⟨A, f⟩ := aux_sym_9236 _ ((aux_sym_9261 D.L ℤ).det.sign • a).isIntegral_coe
    refine ⟨A *ᵥ y, (aux_eq_lem_724 (Int.castRingHom ℚ) A y).trans ((congrArg₂ _ f e).trans ?_)⟩
    rw [mulVec_mulVec _ η, t, ← mulVec_mulVec _ (ρ _) η, mulVec_mulVec _ η, map_zsmul (algebraMap _ K), smul_smul, Int.mul_sign_self, map_zsmul,
      smul_mulVec, mulVec_smul, Nat.cast_mul, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ (Int.natAbs _)]
    rfl
  obtain ⟨j, m', rfl⟩ := Finset.mem_image.1 m
  replace m := (Finset.mem_filter.1 m').2
  have aux_sym_2778 : ∀ B, |(aux_sym_9261 (E j).L ℤ).det| ≤ ((X + B + 2) ^ ((n + 1) * n + 1) : ℕ) := fun B => (e2 j).2.2.2.2.1.trans (Nat.cast_le.2 ((aux_sym_7858 j).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul (aux_sym_5555.trans ((Nat.pow_le_pow_left (aux_sym_8270 b₀.2.2.2.2.1) _).trans (up (aux_sym_5336.trans l)))) (aux_sym_8270 k')) _).trans
      ((pow_mul (X + 2) (n + 1) _).ge.trans ((up ((Nat.mul_le_mul_left _ (m.trans_le l)).trans (Nat.le_succ _))).trans
        (Nat.pow_le_pow_left (by omega) _))))))
  rw [show D.n / D'.n = (E j).n / D'.n by rw [m]]
  refine ⟨e1 j, m, ⟨(e2 j).1, (e2 j).2.1, (e2 j).2.2.1, (e2 j).2.2.2.1, (aux_sym_2778 0).trans (Nat.cast_le.2 (aux_sym_8753 X)), (e2 j).2.2.2.2.2⟩,
    fun t' t B l₀ y x f e p => ?_, (aux_sym_1254 _ D' _ 1 _ (e1 j) s' (e2 j)).imp fun J p => ⟨p.1, fun M k r z Δ a =>
      ⟨fun i => p.2.1 M M k _ a.pos.2.2.1 (aux_sym_5190 s' r' (aux_sym_755 j) (e2 j) (aux_sym_6595 j) (aux_sym_8197 j) a.pos.2.1 a.pos.2.2.1) (a.aux_sym_4243 i),
        fun M' k' f => p.2.2 M k r z Δ M' k' f a⟩⟩⟩
  obtain ⟨l₁, ⟨g, ⟨g1, g2, aux_sym_8244⟩, aux_sym_10718⟩, aux_sym_1654⟩ := aux_decl_55 s' r' (aux_sym_755 j) (e2 j) (aux_sym_6595 j) (aux_sym_8197 j) (x 0).1 f
  have t := u1 (X + B) ((n + 1) * n)
  refine ⟨l₁, ⟨g, ⟨g1, g2, aux_lem_9774 aux_sym_8244 (le_trans (by omega) (aux_sym_8753 _))⟩, aux_sym_10718⟩, ?_, aux_lem_29261 (sp D' _ _ _ _ y
    ⟨l'.trans l, s', k'.trans (Nat.cast_le.2 (by omega)), by omega⟩ ⟨m.trans_le l, e1 j, aux_sym_2778 B, by omega⟩ (e2 j) (aux_lem_29261 p (by omega)))
    ((pow_mul _ _ _).ge.trans (up (Nat.mul_le_mul_left _ c.le_succ)))⟩
  change aux_sym_4062 l₁ *ᵥ aux_sym_4062 (ι j) *ᵥ y = _
  rw [mulVec_mulVec, ← aux_eq_lem_15563, aux_sym_1654, aux_eq_lem_15563, ← mulVec_mulVec]
  exact congrArg _ e

end aux_sym_6671.aux_sym_4354
