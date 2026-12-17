import Proofs.NumberField.NumberFieldMatrixTrace13
import Proofs.NumberField.NumberFieldMatrixFinrank52

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078 aux_sym_9078.aux_sym_7320
open aux_sym_2832.aux_sym_7288 (aux_sym_10014 aux_sym_9860)
open aux_sym_2859 (aux_decl_845 aux_sym_3395)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def aux_sym_4500 {R : Type} [CommRing R] (c : R) (A : AuxNs196 (g + r) R) : Prop :=
  ∀ j i, A (.inr (Fin.natAdd g j)) i = if .inr (Fin.natAdd g j) = i then c else 0
theorem aux_sym_4500.mul {R : Type} [CommRing R] {c d : R} {A B : AuxNs196 (g + r) R} (a : aux_sym_4500 c A) (b : aux_sym_4500 d B) : aux_sym_4500 (c * d) (A * B) :=
  fun j i => by simp only [mul_apply, a j, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, b j, mul_ite,
    mul_zero]
theorem aux_sym_4500.map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {c : R} {A : AuxNs196 (g + r) R} (a : aux_sym_4500 c A) :
    aux_sym_4500 (f c) (f.mapMatrix A) := fun j i => (congrArg f (a j i)).trans (by rw [apply_ite f, map_zero])
theorem aux_lem_11863 {c : ℚ} {A : AuxNs196 (g + r) ℤ} (a : aux_sym_4500 c (aux_sym_3395 A)) : aux_sym_4500 c.num A := fun j i =>
  (congrArg Rat.num (a j i)).trans (apply_ite Rat.num _ _ _)
theorem aux_lem_27284 {σ} {T T' : aux_sym_3628 (g + r)} {u} (mk : RingHomComplexStruct2 σ T T' u) (N : ℕ) : aux_sym_4500 1 (u N) := fun j i => by
  rw [mk.row, Pi.single_apply]
  exact if_congr eq_comm rfl rfl
def matrixSubmoduleDef_2 (g r : ℕ) : Submodule ℚ (AuxNs196 (g + r) ℚ) where
  carrier := {A | ∃ c, aux_sym_4500 c A}
  zero_mem' := ⟨0, fun _ _ => (ite_self _).symm⟩
  add_mem' := fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, fun j i => by rw [Matrix.add_apply, a, b, ite_add_ite, add_zero]⟩
  smul_mem' := fun t _ ⟨c, a⟩ => ⟨t * c, fun j i => by rw [Matrix.smul_apply, a, smul_eq_mul, mul_ite, mul_zero]⟩

theorem aux_eq_lem_6486 {R : Type} [CommRing R] (A : AuxNs196 (g + r) R) (j : Fin r) :
    (Aᵀ * J _ R) *ᵥ low R g j = A (.inr (Fin.natAdd g j)) := by
  ext i
  simp [low, J, mul_apply, one_apply]

theorem aux_iff_lem_675 {R : Type} [CommRing R] {A B : AuxNs196 (g + r) R} (h : Bᵀ * J _ R = J _ R * A) (c : R) :
    (∀ j, A *ᵥ low R g j = c • low R g j) ↔ aux_sym_4500 c B := forall_congr' fun j => by
  rw [← funext_iff, show (fun i => if .inr (Fin.natAdd g j) = i then c else 0) = (c • 1 : AuxNs196 (g + r) R) (.inr (Fin.natAdd g j)) from
    funext fun i => by simp [one_apply], ← aux_eq_lem_6486 B, ← aux_eq_lem_6486 (c • 1), h, transpose_smul, transpose_one, smul_one_mul,
    smul_mulVec, ← mulVec_mulVec, ← mulVec_smul]
  refine ⟨congrArg _, fun h => ?_⟩
  simpa [← mul_assoc, J_squared, neg_mulVec, mulVec_smul] using congrArg (J _ R *ᵥ ·) h

theorem aux_eq_lem_6043 {R : Type} [CommRing R] {A B : AuxNs196 (g + r) R} {c d : R} (hA : ∀ j, A *ᵥ low R g j = c • low R g j)
    (hB : aux_sym_4500 d B) : aux_sym_8626 (A * B) = aux_sym_8626 A * aux_sym_8626 B := by
  have ne : ∀ (i : Fin g) (j : Fin r), Fin.castAdd r i ≠ Fin.natAdd g j := fun i j h => by
    have := congrArg Fin.val h
    simp at this
    omega
  ext a b
  have : ∀ j, A (Sum.map (Fin.castAdd r) (Fin.castAdd r) a) (.inl (Fin.natAdd g j)) = 0 := fun j => by
    have := congrFun (hA j) (Sum.map (Fin.castAdd r) (Fin.castAdd r) a)
    rcases a with a | a <;> simpa [low, ne] using this
  rcases b with b | b <;> simp [aux_sym_8626, mul_apply, Fin.sum_univ_add, this, hB _, (ne _ _).symm]

theorem eq_zero_of_matrix_lem_33 {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {U V a ω : Matrix n n R} {k : ℤ}
    (hω : ω * ω = -1) (hk : Uᵀ * ω * U = k • ω) (hV : V * U = 1) (ha : aᵀ * ω + ω * a = 0) :
    (k • V)ᵀ * ω = ω * U ∧ (U * a * V)ᵀ * ω + ω * (U * a * V) = 0 := by
  have hU := mul_eq_one_comm.1 hV
  have e1 : (k • V)ᵀ * ω = ω * U := by
    rw [transpose_smul, smul_mul_assoc, ← mul_smul_comm, ← hk, mul_assoc, ← mul_assoc, ← transpose_mul, hU, transpose_one, one_mul]
  have e2 : Uᵀ * ω = k • ω * V := by rw [← hk, mul_assoc, hU, mul_one]
  refine ⟨e1, ?_⟩
  rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, e2, ← mul_assoc ω, ← mul_assoc ω, ← e1, transpose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, ← smul_add, ← mul_add]
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ha, zero_mul, mul_zero, smul_zero]

theorem finrank_le_lem_59 {G : ℕ} {u u' : ℕ → AuxNs196 G ℤ} {𝔩 h_step_24355 : Lie G} (h : ∀ N, 0 < N → AuxNs1940 N (u' N * u N) 1)
    (hc : AuxNs339 u (aux_sym_212 𝔩) (aux_sym_212 h_step_24355)) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ h_step_24355 := by
  have h1 := aux_iff_lem_503.1 (h 2 two_pos)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  rw [← Nat.pow_le_pow_iff_right one_lt_two, ← aux_sym_7320.T.finrank_card_eq_lem_8 two_pos, ← aux_sym_7320.T.finrank_card_eq_lem_8 two_pos]
  exact Nat.card_le_card_of_injective (fun x => ⟨aux_sym_3555 2 (u 2) * x * aux_sym_3555 2 (u' 2), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc 2 two_pos A hA
      refine ⟨⟨B, hB⟩, show aux_sym_3555 2 B = aux_sym_3555 2 (u 2) * aux_sym_3555 2 A * aux_sym_3555 2 (u' 2) from ?_⟩
      rw [← map_mul, aux_iff_lem_503.1 e, map_mul, mul_assoc, h2, mul_one]⟩) fun x y e => Subtype.ext (by
    have := congrArg (fun z => aux_sym_3555 2 (u' 2) * z.1 * aux_sym_3555 2 (u 2)) e
    simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (aux_sym_3555 2 (u' 2)) (aux_sym_3555 2 (u 2)), mul_one] using this)

def submoduleSubalgebraDef (τ : aux_sym_3628 g) : Submodule ℚ (AuxNs196 g ℚ) := Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (aux_sym_212 (aux_sym_9078.aux_decl_364 τ)))

theorem eq_of_submodule_lem_13 {G L : ℕ} {W : Submodule ℚ (AuxNs196 G ℚ)} {x y : AuxNs196 G ℤ} (h : aux_sym_3395 y ∈ W) (e : aux_sym_3555 L x = aux_sym_3555 L y) {t : AuxNs196 G ℚ}
    (ht : t = aux_sym_3395 x) : ∃ w ∈ W, ∃ z, t = w + aux_sym_3395 ((L : ℤ) • z) := by
  obtain ⟨z, rfl⟩ := aux_sym_2859.aux_sym_4059.1 (aux_iff_lem_503.2 e)
  exact ⟨_, h, z, ht.trans (aux_sym_2859.aux_eq_lem_3650 _ _)⟩

theorem aux_eq_lem_10970 {R : Type} [Ring R] {U V A Y Z W : R} (aux_sym_7635 : V * U = 1) (aux_sym_4725 : U * V = 1) (c0 : V * Z = Y * V)
    (c1 : U * (A * Y - Y * A) = W * U) : U * A * V * Z - Z * (U * A * V) = W := by
  linear_combination (norm := noncomm_ring) U * A * c0 + aux_sym_4725 * (Z * U * A * V) - U * c0 * (U * A * V) -
    U * Y * aux_sym_7635 * (A * V) + c1 * V + W * aux_sym_4725

theorem aux_eq_lem_15295 {R : Type} [Ring R] {U V A B B' ψ : R} {m : ℤ} (aux_sym_4725 : U * V = 1) (c1 : U * B = B' * U)
    (c2 : U * (m • A - B) = ψ * U) : m • (U * (A * V)) = B' + ψ := by
  rw [← mul_one (B' + ψ), ← aux_sym_4725, ← mul_assoc (B' + ψ), add_mul, ← c1, ← c2, ← mul_add, add_sub_cancel, mul_smul_comm,
    smul_mul_assoc, mul_assoc]

theorem aux_eq_lem_11469 {σ} {T T' : aux_sym_3628 (g + r)} {u} (mk : RingHomComplexStruct2 σ T T' u) {L : ℕ} (h : 0 < L) {V A : AuxNs196 (g + r) ℤ}
    (aux_sym_7635 : aux_sym_3555 L V * aux_sym_3555 L (u L) = 1) (sp : aux_sym_2941 (aux_sym_345 A)) : ∃ k : ℤ, (k • aux_sym_3555 L V)ᵀ * J _ _ = J _ _ * aux_sym_3555 L (u L) ∧
      aux_sym_3555 L ((u L * A * V)ᵀ * J _ ℤ + J _ ℤ * (u L * A * V)) = aux_sym_3555 L 0 := by
  have aux_sym_7711 : Aᵀ * J _ ℤ + J _ ℤ * A = 0 := aux_sym_7320.T.aux_sym_5009 (by
    rw [aux_sym_7320.T.aux_eq_lem_7101, aux_sym_7320.T.aux_sym_2869, aux_sym_7320.T.aux_sym_2869, aux_sym_7320.T.aux_sym_9508]
    exact sp.trans (map_zero aux_sym_2859.aux_sym_1763).symm)
  obtain ⟨k, -, hk⟩ := mk.mul L h
  have j : aux_sym_3555 L (J (Fin (g + r)) ℤ) = J _ _ := Matrix.map_J _ _
  have t : ∀ y : AuxNs196 (g + r) ℤ, aux_sym_3555 L yᵀ = (aux_sym_3555 L y)ᵀ := fun _ => rfl
  have := congrArg (aux_sym_3555 L) aux_sym_7711
  simp only [aux_iff_lem_503, map_mul, map_zsmul, map_add, map_zero, j, t] at hk this ⊢
  exact ⟨k, eq_zero_of_matrix_lem_33 (J_squared _ _) hk aux_sym_7635 this⟩

theorem aux_eq_lem_12620 {σ} {T T' : aux_sym_3628 (g + r)} {u} (mk : RingHomComplexStruct2 σ T T' u) {L : ℕ} (h : 0 < L) {V A : AuxNs196 (g + r) ℤ}
    (aux_sym_7635 : aux_sym_3555 L V * aux_sym_3555 L (u L) = 1) (hV : aux_sym_4500 1 V) (p : auxDef_2505 (aux_sym_345 A)) {d : ℤ} (hA : aux_sym_4500 d A) :
    aux_sym_3555 L (aux_sym_8626 (u L)) * aux_sym_3555 L (aux_sym_8626 V) = 1 ∧ aux_sym_3555 L (aux_sym_8626 (u L * A * V)) = aux_sym_3555 L (aux_sym_8626 (u L)) * (aux_sym_3555 L (aux_sym_8626 A) * aux_sym_3555 L (aux_sym_8626 V)) := by
  obtain ⟨k, s1, -⟩ := aux_eq_lem_11469 mk h aux_sym_7635 p.1
  obtain ⟨-, c, hc⟩ := p
  have r' := hV.map (Int.castRingHom (ZMod L))
  have lo := (aux_iff_lem_675 s1 k).2 fun j i => (congrArg (k • ·) (r' j i)).trans (by split_ifs <;> simp)
  refine ⟨(aux_eq_lem_6043 lo r').symm.trans ((congrArg aux_sym_8626 (mul_eq_one_comm.1 aux_sym_7635)).trans
    (submatrix_one _ ((Fin.castAdd_injective _ _).sumMap (Fin.castAdd_injective _ _)))), ?_⟩
  rw [← map_mul, mul_assoc, show aux_sym_8626 A * aux_sym_8626 V = aux_sym_8626 (A * V) from aux_sym_7320.T.aux_sym_5009 ((aux_sym_7320.T.aux_sym_2869 _ _).trans
    ((congrArg aux_sym_8626 (aux_sym_7320.T.aux_sym_2869 _ _)).trans (aux_eq_lem_6043 hc (hV.map (Int.castRingHom ℚ)))).symm)]
  exact (congrArg aux_sym_8626 (map_mul (aux_sym_3555 L) _ _)).trans (aux_eq_lem_6043 lo ((hA.mul hV).map (Int.castRingHom (ZMod L))))

theorem aux_lt_lem_402 (f : Frame) {σ} {τ τ' : aux_sym_3628 g} {u} (mk : AuxNs1714 σ τ τ' u) {𝔩 h_step_24355} (hl : AuxNs85 𝔩 τ) (hl' : AuxNs85 h_step_24355 τ')
    {a : AuxNs196 g ℤ} (h : ∃ b ∈ 𝔩, aux_sym_345 a - b ∈ aux_decl_845 (-aux_sym_822 τ)) : ∃ m : ℕ, 0 < m ∧ ∀ L, 0 < L → ∃ y, aux_sym_3395 y ∈ h_step_24355.toSubmodule ⊔ submoduleSubalgebraDef τ' ∧
      ∀ V, aux_sym_3555 L (u L) * V = 1 → (m : ℤ) • (aux_sym_3555 L (u L) * (aux_sym_3555 L a * V)) = aux_sym_3555 L y := by
  obtain ⟨b, hb, en⟩ := h
  obtain ⟨m, B, m0, hB⟩ := aux_sym_2859.aux_lem_18546 b
  obtain ⟨𝔨, t, aux_sym_741, -, -, le, -⟩ := (f.aux_sym_9489 g σ _ _ _ mk).2 𝔩 hl.1
  have kl := ((f.aux_sym_6765 g 𝔨 _).2 t).2.2 h_step_24355 _ hl'.1.1 (hl'.2.2 ▸ fun x hx => ⟨hx.1, aux_sym_7320.T.aux_sym_7129 (le hl.2.1) hx.2⟩)
  obtain ⟨⟨w, -, aux_sym_5892⟩, a3⟩ := f.aux_sym_9185 g σ _ _ _ mk
  obtain ⟨φ, aux_sym_3262, aux_sym_2139⟩ := a3 (aux_sym_345 ((m : ℤ) • a - B)) (by
    rw [aux_sym_7320.T.aux_eq_lem_11200, aux_sym_7320.T.aux_eq_lem_8133, show aux_sym_345 B = _ from hB.symm, Int.cast_natCast, ← smul_sub, aux_sym_7320.T.aux_eq_lem_5416,
      mul_smul_comm, smul_mul_assoc]
    exact congrArg _ (neg_injective ((neg_mul _ _).symm.trans (en.trans (mul_neg _ _)))))
  obtain ⟨ψ, rfl, hψ⟩ := aux_lem_27155 mk.aux_sym_6375 aux_sym_5892 aux_sym_3262
  refine ⟨m, m0, fun L h_step_43083 => ?_⟩
  obtain ⟨B', h1, c1⟩ := aux_sym_741 L h_step_43083 B (show aux_sym_3395 B ∈ 𝔩 from hB ▸ 𝔩.smul_mem _ hb)
  have c2 := hψ L h_step_43083
  simp only [aux_iff_lem_503, map_mul, map_sub, map_zsmul] at c1 c2
  refine ⟨B' + ψ, ?_, fun V hV => (aux_eq_lem_15295 hV c1 c2).trans (map_add _ _ _).symm⟩
  rw [aux_sym_2859.aux_eq_lem_3650]
  exact Submodule.add_mem_sup (kl h1) ((aux_iff_lem_1634 f mk.tgt _).1 ((neg_mul _ _).trans ((congrArg _ aux_sym_2139).trans (mul_neg _ _).symm)))

theorem aux_lem_26351 (x : Ext) {σ} {T T' : aux_sym_3628 (g + r)} {u} (mk : RingHomComplexStruct2 σ T T' u) {𝔲 : Sub r} (aux_sym_4960 : aux_sym_9860 𝔲) :
    AuxNs339 u (aux_sym_212 (aux_sym_10014 𝔲 T)) (aux_sym_212 (aux_sym_10014 𝔲 T')) := by
  obtain ⟨u', mk', aux_sym_1850⟩ := ((x.aux_sym_7594.2.1 g r).1 σ T T' u mk).1
  obtain ⟨𝔩, hl⟩ := (aux_lem_11971 x.fr g _ mk.pure.src).2.2.1
  obtain ⟨h_step_24355, hl'⟩ := (aux_lem_11971 x.fr g _ mk.pure.tgt).2.2.1
  replace aux_sym_1850 : ∀ L, 0 < L → aux_sym_3555 L (u' L) * aux_sym_3555 L (u L) = 1 := fun L h => by
    simpa only [map_mul, map_one] using aux_iff_lem_503.1 (aux_sym_1850 L h)
  intro N aux_sym_3759 A hA
  obtain ⟨p, co, en⟩ := (aux_lem_25848 x mk.src aux_sym_4960 hl _).1 hA
  obtain ⟨d, row⟩ : ∃ d, aux_sym_4500 d A := p.2.elim fun c hc => ⟨_, aux_lem_11863 ((aux_iff_lem_675 (A := -aux_sym_3395 A)
    ((eq_neg_of_add_eq_zero_left p.1).trans (mul_neg _ _).symm) (-c)).1 fun j => by
      rw [neg_mulVec, neg_smul]; exact congrArg _ (hc j))⟩
  obtain ⟨e, e0, H⟩ := approx (fun L => u L * A * u' L) (aux_sym_212 (aux_sym_10014 𝔲 T')) fun y H => by
    have h_step_34343 : aux_sym_2941 y := H _ (LinearMap.mulRight ℚ (J _ ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap +
      LinearMap.mulLeft ℚ (J _ ℚ)) ⊥ 1 one_pos fun L h_step_43083 => eq_of_submodule_lem_13 (map_zero aux_sym_2859.aux_sym_1763)
        (aux_eq_lem_11469 mk h_step_43083 (aux_sym_1850 L h_step_43083) p.1).choose_spec.2 (by
          clear * -
          rw [aux_sym_2859.aux_eq_lem_3650, aux_sym_2859.aux_eq_lem_7136 _ (J _ ℤ), aux_sym_2859.aux_eq_lem_7136 (J _ ℤ), show aux_sym_3395 (J _ ℤ) = _ from aux_sym_7320.T.aux_sym_9508, Nat.cast_one, one_smul]
          rfl)
    refine (aux_lem_25848 x mk.tgt aux_sym_4960 hl' y).2 ⟨h_step_34343, ?_⟩ (fun Y hY => ?_) ?_
    · obtain ⟨c, hc⟩ := H _ LinearMap.id (matrixSubmoduleDef_2 g r) 1 one_pos fun L h_step_43083 => eq_of_submodule_lem_13 (L := L) (W := matrixSubmoduleDef_2 g r)
        ⟨_, (((aux_lem_27284 mk L).mul row).mul (aux_lem_27284 mk' L)).map (Int.castRingHom ℚ)⟩ rfl (one_smul ℚ _)
      exact ⟨-c, fun j => neg_injective (by
        rw [← neg_mulVec, neg_smul, neg_neg]
        exact (aux_iff_lem_675 ((eq_neg_of_add_eq_zero_left h_step_34343).trans (mul_neg _ _).symm) c).2 hc j)⟩
    · obtain ⟨m, Z, m0, aux_sym_5944⟩ := aux_sym_2859.aux_lem_18546 Y
      refine H _ (LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y) (aux_sym_2974 𝔲 T').toSubmodule m m0 fun L h_step_43083 => ?_
      clear H
      obtain ⟨Y₀, h0, c0⟩ := (x.aux_sym_7594.2.2 g r _ _ _ _ 𝔲 mk' aux_sym_4960).2 L h_step_43083 Z (Set.mem_of_eq_of_mem aux_sym_5944.symm
        ⟨(aux_sym_2974 𝔲 T').smul_mem _ hY.1, Submodule.smul_mem _ (m : ℚ) hY.2⟩)
      obtain ⟨W, h1, c1⟩ := (x.aux_sym_7594.2.2 g r _ _ _ _ 𝔲 mk aux_sym_4960).2 L h_step_43083 (A * Y₀ - Y₀ * A) (by
        rw [aux_sym_7320.T.aux_eq_lem_11200, aux_sym_7320.T.aux_sym_2869, aux_sym_7320.T.aux_sym_2869]; exact co _ h0)
      refine eq_of_submodule_lem_13 (x := u L * A * u' L * Z - Z * (u L * A * u' L)) h1.1 ?_ ?_
      · simp only [aux_iff_lem_503, map_mul, map_sub] at c0 c1 ⊢
        exact aux_eq_lem_10970 (aux_sym_1850 L h_step_43083) (mul_eq_one_comm.1 (aux_sym_1850 L h_step_43083)) c0 c1
      · clear * - aux_sym_5944
        change _ = aux_sym_345 _
        rw [aux_sym_7320.T.aux_eq_lem_11200, aux_sym_7320.T.aux_sym_2869 _ Z, aux_sym_7320.T.aux_sym_2869 Z, show aux_sym_345 Z = _ from aux_sym_5944.symm, mul_smul_comm, smul_mul_assoc,
          ← smul_sub]
        rfl
    · obtain ⟨m, m0, h⟩ := aux_lt_lem_402 x.fr mk.pure hl hl' (a := aux_sym_8626 A) en
      obtain ⟨b', hb', a, ha, e⟩ := Submodule.mem_sup.1 (H _ ⟨⟨aux_sym_8626, fun _ _ => rfl⟩, fun _ _ => rfl⟩
        (h_step_24355.toSubmodule ⊔ submoduleSubalgebraDef (aux_sym_358 T')) m m0 fun L h_step_43083 => (h L h_step_43083).elim fun y h =>
          have q := aux_eq_lem_12620 mk h_step_43083 (aux_sym_1850 L h_step_43083) (aux_lem_27284 mk' L) p row
          eq_of_submodule_lem_13 (x := (m : ℤ) • aux_sym_8626 (u L * A * u' L)) h.1 ((map_zsmul _ _ _).trans ((congrArg _ q.2).trans (h.2 _ q.1)))
            (aux_sym_7320.T.aux_eq_lem_8133 m _).symm)
      exact ⟨b', hb', Set.mem_of_eq_of_mem (sub_eq_iff_eq_add'.2 e.symm) ((aux_iff_lem_1634 x.fr mk.pure.tgt a).2 ha)⟩
  obtain ⟨y, hy, c1⟩ := H N aux_sym_3759
  refine ⟨y, hy, aux_iff_lem_503.2 ?_⟩
  have d := dvd_mul_left N e
  rw [map_mul, map_mul, ← aux_iff_lem_503.1 c1, map_mul, map_mul, ← aux_iff_lem_503.1 (mk.aux_sym_6375 N _ (by positivity) d),
    ← aux_iff_lem_503.1 (mk'.aux_sym_6375 N _ (by positivity) d), mul_assoc _ (aux_sym_3555 N (u' N)), aux_sym_1850 N aux_sym_3759, mul_one]

theorem aux_lem_15201 : auxDef_6193 := fun x _ g r σ T T' u 𝔲 mk aux_sym_4960 => by
  obtain ⟨u', mk', aux_sym_1850⟩ := ((x.aux_sym_7594.2.1 g r).1 σ T T' u mk).1
  obtain ⟨u'', -, aux_sym_795⟩ := ((x.aux_sym_7594.2.1 g r).1 _ _ _ _ mk').1
  exact ⟨(finrank_le_lem_59 aux_sym_1850 (aux_lem_26351 x mk aux_sym_4960)).antisymm (finrank_le_lem_59 aux_sym_795 (aux_lem_26351 x mk' aux_sym_4960)), aux_lem_26351 x mk aux_sym_4960⟩

end aux_sym_2832.aux_sym_2594
