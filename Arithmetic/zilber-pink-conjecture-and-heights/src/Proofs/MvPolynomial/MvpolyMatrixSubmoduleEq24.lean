import Proofs.MvPolynomial.MvpolyMatrixTraceEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace aux_sym_918

theorem aux_eq_lem_1022 {D : ℕ} {B : AuxNs196 g ℤ} (h : AuxNs1940 D B 0) : ∃ B' : AuxNs196 g ℤ, B = (D : ℤ) • B' := by
  choose z hz using h
  exact ⟨Matrix.of z, by ext i j; simpa using hz i j⟩
theorem aux_lem_25299 {D N : ℕ} (hD : 0 < D) {A B : AuxNs196 g ℤ} (h : AuxNs1940 (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    AuxNs1940 N A B := fun i j => by
  have := h i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 hD.ne') this
theorem aux_lem_3095 (D : ℕ) (A : AuxNs196 g ℤ) : AuxNs1940 D ((D : ℤ) • A) 0 := fun i j => by
  rw [sub_zero, Matrix.smul_apply, smul_eq_mul]; exact Dvd.intro _ rfl
theorem aux_lem_10874 {N : ℕ} {u v : AuxNs196 g ℤ} (h : AuxNs1940 N (v * u) 1) : AuxNs1940 N (u * v) 1 := by
  rw [aux_sym_4059, map_mul, map_one] at *
  exact mul_eq_one_comm.1 h
theorem aux_sym_3186 {D N : ℕ} (hD : 0 < D) {u₁ aux_sym_2424 v A C : AuxNs196 g ℤ} (aux_sym_6589 : AuxNs1940 D (u₁ * v) 1)
    (h : AuxNs1940 (D * N) (aux_sym_2424 * ((D : ℤ) • A)) (C * u₁)) : ∃ B, C = (D : ℤ) • B ∧ AuxNs1940 N (aux_sym_2424 * A) (B * u₁) := by
  have a := aux_sym_10034 (aux_sym_7137 (Dvd.intro N rfl) h) (aux_sym_7878 D v)
  have b := aux_sym_10034 (aux_sym_7878 D C) aux_sym_6589
  rw [mul_one, ← mul_assoc] at b
  rw [mul_smul_comm, smul_mul_assoc] at a
  obtain ⟨B, rfl⟩ := aux_eq_lem_1022 (aux_sym_10467 (aux_lem_27892 b) (aux_sym_10467 (aux_lem_27892 a) (aux_lem_3095 _ _)))
  rw [mul_smul_comm, smul_mul_assoc] at h
  exact ⟨B, rfl, aux_lem_25299 hD h⟩
theorem aux_lem_27155 {u₁ aux_sym_2424 : ℕ → AuxNs196 g ℤ} (c₁ : ∀ N N', 0 < N' → N ∣ N' → AuxNs1940 N (u₁ N) (u₁ N'))
    (c₂ : ∀ N N', 0 < N' → N ∣ N' → AuxNs1940 N (aux_sym_2424 N) (aux_sym_2424 N')) (i₁ : ∀ N, 0 < N → ∃ v, AuxNs1940 N (u₁ N * v) 1)
    {A : AuxNs196 g ℤ} {β : AuxNs196 g ℚ} (h : aux_sym_5838 u₁ aux_sym_2424 (aux_sym_345 A) β) :
    ∃ B, aux_sym_345 B = β ∧ ∀ N, 0 < N → AuxNs1940 N (aux_sym_2424 N * A) (B * u₁ N) := by
  obtain ⟨D, A', C, hD, eA, aux_sym_2158, c⟩ := h
  obtain rfl : A' = (D : ℤ) • A := aux_sym_5009 (by rw [eA, aux_eq_lem_8133, Int.cast_natCast])
  have k : ∀ N, 0 < N → ∃ B, aux_sym_345 B = β ∧ AuxNs1940 N (aux_sym_2424 N * A) (B * u₁ N) := fun N hN => by
    have p := Nat.mul_pos hD hN
    obtain ⟨v, aux_sym_6589⟩ := i₁ _ p
    obtain ⟨B, rfl, hB⟩ := aux_sym_3186 hD (aux_sym_7137 (Dvd.intro N rfl) aux_sym_6589) (c _ p)
    rw [aux_eq_lem_8133, Int.cast_natCast] at aux_sym_2158
    exact ⟨B, smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') aux_sym_2158,
      aux_sym_10467 (aux_sym_10034 (c₂ N _ p (Dvd.intro_left D rfl)) (aux_sym_7878 _ _))
        (aux_sym_10467 hB (aux_sym_10034 (aux_sym_7878 _ _) (aux_lem_27892 (c₁ N _ p (Dvd.intro_left D rfl)))))⟩
  obtain ⟨B, hB, -⟩ := k 1 one_pos
  refine ⟨B, hB, fun N hN => ?_⟩
  obtain ⟨B', hB', h⟩ := k N hN
  rwa [aux_sym_5009 (hB.trans hB'.symm)]

theorem aux_sym_65 (h2 : AuxNs459) (g2 : auxDef_5313) (aux_sym_8244 : auxDef_798) : AuxNs195 := by
  have aux_sym_9941 : ∀ g σ (u u' : ℕ → AuxNs196 g ℤ) N, 0 < N → AuxNs1940 N (u N * u' N) 1 → ∀ x x', aux_sym_2561 σ u N x x' →
      aux_sym_2561 σ.symm u' N x' x := by
    rintro g σ u u' N hN c x x' ⟨v, mv, aux_sym_3836⟩
    obtain ⟨v', h_step_56152, h_step_34110⟩ := (aux_sym_8244 g σ x x' v mv).1
    refine ⟨v', h_step_56152, ?_⟩
    have a := aux_sym_10034 (aux_sym_7878 N (v' N)) (aux_sym_10467 (aux_sym_10034 aux_sym_3836 (aux_sym_7878 N (u' N))) c)
    have b := aux_sym_10034 (h_step_34110 N hN) (aux_sym_7878 N (u' N))
    rw [mul_one, ← mul_assoc] at a
    rw [one_mul] at b
    exact aux_sym_10467 (aux_lem_27892 a) b
  intro g σ τ τ' u mk
  obtain ⟨u', mk', c⟩ := (aux_sym_8244 g σ τ τ' u mk).1
  refine ⟨⟨u', mk', fun N hN => ⟨c N hN, aux_lem_10874 (c N hN), fun x x' =>
    ⟨aux_sym_9941 g σ u u' N hN (aux_lem_10874 (c N hN)) x x', aux_sym_9941 g σ.symm u' u N hN (c N hN) x' x⟩⟩⟩, fun γ τ'' u'' m => ?_⟩
  rw [aux_sym_4863 h2] at m
  obtain ⟨β, hβ, aux_sym_3262, e⟩ := g2 g σ τ τ' τ'' u u'' _ ((h2 g).2.1 γ).1 mk m
  obtain ⟨B, rfl, hB⟩ := aux_lem_27155 mk.aux_sym_6375 m.aux_sym_6375 (fun N hN => ⟨u' N, aux_lem_10874 (c N hN)⟩) aux_sym_3262
  have j : aux_sym_345 (J (Fin g) ℤ) = J (Fin g) ℚ := eq_of_ring_hom_lem_8 (Int.castRingHom ℚ)
  refine ⟨⟨B, SymplecticGroup.mem_iff.2 (aux_sym_5009 ?_)⟩, by rw [aux_sym_4863 h2]; exact e, hB⟩
  rw [aux_sym_2869, aux_sym_2869, j]
  exact SymplecticGroup.mem_iff.1 hβ

theorem aux_sym_5918 : matrixDef_101 := by
  intro κ κ' _ _ L
  classical
  let f : (κ → ℚ) →ₗ[ℚ] κ' → ℚ := (L.map (Int.cast : ℤ → ℚ)).mulVecLin
  obtain ⟨s₁, h₁⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s₂, h₂⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hs : ∀ x, f (s₁ (s₂ (f x))) = f x := fun x => by
    have a : s₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun h₂ (f.rangeRestrict x)
    rw [a]; exact congrArg Subtype.val (LinearMap.congr_fun h₁ (f.rangeRestrict x))
  have cf : ∀ x : κ → ℤ, f (fun j => x j) = fun i => (((L *ᵥ x) i : ℤ) : ℚ) := fun x => by
    funext i; simp [f, Matrix.mulVec, dotProduct]
  obtain ⟨D, hD, r, hr⟩ := aux_lem_739 fun p : κ × κ' => s₁ (s₂ (Pi.single p.2 1)) p.1
  refine ⟨D, hD, fun N x hx => ?_⟩
  choose w hw using hx
  refine ⟨fun j => x j - N * ∑ i, r (j, i) * w i, ?_, fun j => by simp⟩
  have e : f (fun j => x j) = ∑ i, ((N : ℚ) * w i * D) • Pi.single i 1 := by
    rw [cf]; funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hw i]
    push_cast; ring
  have e' : (fun j => ((x j - N * ∑ i, r (j, i) * w i : ℤ) : ℚ)) = (fun j => (x j : ℚ)) - s₁ (s₂ (f fun j => x j)) := by
    funext j
    rw [e, map_sum, map_sum, Pi.sub_apply, Finset.sum_apply]
    push_cast
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← hr]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have z := cf fun j => x j - N * ∑ i, r (j, i) * w i
  rw [e', map_sub, hs, sub_self] at z
  funext i
  exact Int.cast_eq_zero.1 (congrFun z i).symm

theorem aux_mem_lem_52 {U : Submodule ℚ (AuxNs196 g ℚ)} {N : ℕ} {u v A B : AuxNs196 g ℤ} (aux_sym_6589 : AuxNs1940 N (u * v) 1)
    (hB : aux_sym_345 B ∈ U) (c : AuxNs1940 N (u * A) (B * u)) :
    ∃ Z : AuxNs196 g ℤ, ((1 : ℕ) : ℚ) • LinearMap.id (R := ℚ) (aux_sym_345 (u * A * v)) - (N : ℚ) • aux_sym_345 Z ∈ U := by
  have b := aux_sym_10034 (aux_sym_7878 N B) aux_sym_6589
  rw [mul_one, ← mul_assoc] at b
  obtain ⟨Z, aux_sym_5944⟩ := aux_eq_lem_577 (aux_sym_10467 (aux_sym_10034 c (aux_sym_7878 N v)) b)
  exact ⟨Z, by rw [Nat.cast_one, one_smul, LinearMap.id_apply, aux_sym_5944]; exact hB⟩
theorem aux_decl_16 {u : ℕ → AuxNs196 g ℤ} (aux_sym_6375 : ∀ N N', 0 < N' → N ∣ N' → AuxNs1940 N (u N) (u N')) {N N' : ℕ} (p : 0 < N')
    (d : N ∣ N') {v A C : AuxNs196 g ℤ} (aux_sym_6589 : AuxNs1940 N' (u N' * v) 1) (c : AuxNs1940 N (u N' * A * v) C) :
    AuxNs1940 N (u N * A) (C * u N) := by
  have a := aux_sym_10034 (aux_sym_10034 (aux_lem_27892 (aux_sym_6375 N _ p d)) (aux_sym_7878 N A)) (aux_sym_7137 d (aux_lem_10874 aux_sym_6589))
  rw [mul_one, ← mul_assoc] at a
  exact aux_sym_10467 (aux_lem_27892 a) (aux_sym_10034 c (aux_lem_27892 (aux_sym_6375 N _ p d)))
theorem mem_of_submodule_lem_5 {U : Submodule ℚ (AuxNs196 g ℚ)} {A : AuxNs196 g ℚ}
    (h : ∀ N : ℕ, 0 < N → ∃ Z : AuxNs196 g ℤ, A - (N : ℚ) • aux_sym_345 Z ∈ U) : A ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun l hl => ?_
  obtain ⟨F, hF, r, hr⟩ := sum_lt_lem_19 l
  have k : ∀ N : ℕ, 0 < N → ∃ z : ℤ, (F : ℚ) * l A = N * z := fun N hN => by
    obtain ⟨Z, aux_sym_5944⟩ := h N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ aux_sym_5944
    rw [map_sub, map_smul, smul_eq_mul] at z
    exact ⟨_, by rw [← hr Z]; linear_combination (F : ℚ) * z⟩
  obtain ⟨z, hz⟩ := k 1 one_pos
  obtain ⟨w, hw⟩ := k (z.natAbs + 1) (by omega)
  have : z = ((z.natAbs + 1 : ℕ) : ℤ) * w := Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, Int.cast_natCast, ← hw, hz, Nat.cast_one, one_mul])
  have z0 : z = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨w, this⟩ (by simp only [Int.natAbs_natCast]; omega)
  rw [z0, Int.cast_zero, mul_zero] at hz
  exact (mul_eq_zero.1 hz).resolve_left (Nat.cast_ne_zero.2 hF.ne')

def submoduleDef_140 (τ : aux_sym_3628 g) : Submodule ℚ (AuxNs196 g ℚ) where
  carrier := {A | aux_sym_822 τ * toR A = toR A * aux_sym_822 τ}
  add_mem' := fun {A B} a b => by
    have : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_add, add_mul, a, b]
  zero_mem' := by
    have : toR (0 : AuxNs196 g ℚ) = 0 := by ext i j; simp [toR]
    simp [this]
  smul_mem' := fun c A a => by
    have : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_smul_comm, smul_mul_assoc, a]

theorem aux_sym_9575 (aux_sym_8244 : auxDef_798) (c0 : AuxNs195) (aux_sym_5918 : matrixDef_101) : AuxNs4347 := by
  rintro g σ τ τ' u mk ⟨-, t, st, ht⟩
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have aux_sym_3262 : ∀ A : AuxNs196 g ℤ, aux_sym_345 A ∈ submoduleDef_140 τ → ∃ B, aux_sym_345 B ∈ submoduleDef_140 τ' ∧ ∀ N, 0 < N → AuxNs1940 N (u N * A * u' N) B := by
    intro A hA
    obtain ⟨φ, l, hφ⟩ := (aux_sym_8244 g σ τ τ' u mk).2 _ hA
    obtain ⟨B, rfl, hB⟩ := aux_lem_27155 mk.aux_sym_6375 mk.aux_sym_6375 (lt_of_ring_hom_complex_lem c0 mk) l
    refine ⟨B, hφ, fun N hN => ?_⟩
    have b := aux_sym_10034 (aux_sym_7878 N B) (hu' N hN).2.1
    rw [mul_one, ← mul_assoc] at b
    exact aux_sym_10467 (aux_sym_10034 (hB N hN) (aux_sym_7878 _ _)) b
  have aux_sym_3502 : ∀ {D : ℕ} {A : AuxNs196 g ℚ} {T : AuxNs196 g ℤ}, aux_sym_345 T = (D : ℚ) • A → aux_sym_2941 A → aux_sym_2941 T := fun {D A T} e h => by
    have : aux_sym_8947 g (aux_sym_345 T) = 0 := by rw [e, map_smul, show aux_sym_8947 g A = 0 from h, smul_zero]
    exact aux_iff_lem_1888.1 this
  obtain ⟨D, hD, T, eT⟩ := aux_lem_509 t
  obtain ⟨T', -, aux_sym_10075⟩ := aux_sym_3262 T (eT ▸ (submoduleDef_140 τ).smul_mem _ (ht t st rfl))
  refine ⟨mk.tgt, aux_sym_345 T', ?_, fun A aux_sym_10768 aux_sym_10311 => ?_⟩
  · refine mem_of_submodule_lem_5 (U := ⊥) (A := aux_sym_8947 g (aux_sym_345 T')) fun N hN => ?_
    have := submodule_mem_lem_44 (aux_sym_4059.1 (aux_sym_10075 N hN) ▸ of_ring_hom_complex_lem_7 mk hN (hu' N hN).2.1 (aux_sym_3502 eT st))
    rwa [Nat.cast_one, one_smul] at this
  · obtain ⟨E, hE, A₀, eA⟩ := aux_lem_509 A
    have h_step_17240 : A₀ * T' = T' * A₀ := aux_sym_5009 (by rw [aux_sym_2869, aux_sym_2869, eA, mul_smul_comm, smul_mul_assoc, aux_sym_10311])
    obtain ⟨F, hF, h⟩ := aux_sym_3679 aux_sym_5918 {(aux_sym_8947 g, ⊥), (aux_sym_1028 (aux_sym_345 T), ⊥)} (fun K => u' K * A₀ * u K) (by
      rintro _ (rfl | rfl)
      · exact ⟨1, one_pos, fun K hK => submodule_mem_lem_44 (of_ring_hom_complex_lem_7 mk' hK (hu' K hK).1 (aux_sym_3502 eA aux_sym_10768))⟩
      · refine ⟨1, one_pos, fun K hK => ?_⟩
        have : AuxNs1940 K (u' K * A₀ * u K * T - T * (u' K * A₀ * u K)) 0 := by
          have e1 := aux_sym_4059.1 (aux_sym_10075 K hK)
          have e2 := aux_sym_4059.1 (hu' K hK).1
          have aux_sym_7858 := congrArg (fun z => aux_sym_3555 K (u' K) * aux_sym_3555 K z * aux_sym_3555 K (u K)) h_step_17240
          rw [aux_sym_4059]
          simp only [map_mul, map_one, map_sub, map_zero] at *
          have aux_sym_755 : ∀ z, aux_sym_3555 K (u' K) * (aux_sym_3555 K (u K) * z) = z := fun z => by rw [← mul_assoc, e2, one_mul]
          simp only [← e1, mul_assoc, e2, aux_sym_755, mul_one] at aux_sym_7858
          simp only [mul_assoc, aux_sym_7858, sub_self]
        obtain ⟨Z, aux_sym_5944⟩ := aux_eq_lem_577 this
        refine ⟨Z, ?_⟩
        rw [aux_eq_lem_11200, aux_sym_2869 _ T, aux_sym_2869 T] at aux_sym_5944
        rw [Nat.cast_one, one_smul, aux_eq_lem_8142, aux_sym_5944, Submodule.mem_bot]
        ext i j; simp [aux_sym_345])
    refine aux_sym_10131 (U := submoduleDef_140 τ') hE (eA ▸ mem_of_submodule_lem_5 fun N hN => ?_)
    obtain ⟨B, hB, aux_sym_519⟩ := h N hN
    have aux_sym_8407 : aux_sym_2941 (aux_sym_345 B) := hB _ (Or.inl rfl)
    have aux_sym_6691 : aux_sym_1028 (aux_sym_345 T) (aux_sym_345 B) = 0 := hB _ (Or.inr rfl)
    rw [aux_eq_lem_8142, eT, mul_smul_comm, smul_mul_assoc, ← smul_sub] at aux_sym_6691
    obtain ⟨B', hB', h_step_10525⟩ := aux_sym_3262 B (ht _ aux_sym_8407 (sub_eq_zero.1
      ((smul_eq_zero.1 aux_sym_6691).resolve_left (Nat.cast_ne_zero.2 hD.ne'))))
    have a := aux_sym_10034 (aux_sym_7878 N (u N)) (aux_decl_16 mk'.aux_sym_6375 (Nat.mul_pos hF hN) (Dvd.intro_left F rfl)
      (hu' _ (Nat.mul_pos hF hN)).1 aux_sym_519)
    have b := aux_sym_10034 (hu' N hN).2.1 (aux_sym_7878 N A₀)
    rw [← mul_assoc, ← mul_assoc] at a
    rw [one_mul] at b
    obtain ⟨Z, aux_sym_5944⟩ := aux_eq_lem_577 (aux_sym_10467 (aux_lem_27892 b) (aux_sym_10467 a (h_step_10525 N hN)))
    exact ⟨Z, aux_sym_5944 ▸ hB'⟩

end aux_sym_918
end aux_sym_9078
