import Proofs.Matrix.MatrixRingHomComplex15
import Proofs.Matrix.MatrixTraceFinrank16
import Proofs.IntermediateField.IntermediateFieldMatrixTrace2
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.G
open Matrix Complex aux_sym_9078
open aux_sym_9078.AuxNs6879 (auxDef_12410 L aux_sym_8373 aux_sym_10006 aux_sym_5246 aux_sym_1455 aux_sym_8878 AuxNs2517 aux_sym_7414 aux_sym_7755 aux_decl_24 aux_sym_9701 aux_sym_7331 aux_sym_1357 aux_iff_lem_1224 aux_iff_lem_1830 aux_sym_3970 iff_of_ring_hom_complex_lem_5 aux_sym_10453 aux_sym_5701 aux_sym_6889 aux_sym_2387 aux_lem_30516)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : aux_sym_3628 (g + r)} {u : ℕ → AuxNs196 (g + r) ℤ}

def AuxNs5964 {G : ℕ} (P : ℕ → AuxNs196 G ℂ) (U U' : Set (AuxNs196 G ℚ)) : Prop := ∀ A ∈ U, ∃ A' : ℕ → AuxNs196 G ℚ, (∀ K, A' K ∈ U') ∧
  (aux_sym_5701 fun K => aux_decl_38 (A' K)) ∧ aux_sym_10453 fun K => P K * aux_decl_38 A - aux_decl_38 (A' K) * P K
theorem aux_eq_lem_8533 {G : ℕ} : aux_decl_38 (1 : AuxNs196 G ℚ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem aux_lem_5489 {G : ℕ} {u w : ℕ → AuxNs196 G ℤ} (aux_sym_6375 : ∀ N N', 0 < N' → N ∣ N' → AuxNs1940 N (u N) (u N'))
    (hw : ∀ N, 0 < N → AuxNs1940 N (w N * u N) 1) {U U' : Set (AuxNs196 G ℚ)} (h : AuxNs5964 (fun K => aux_sym_9701 (u K)) U U') : AuxNs339 u U U' := by
  intro N hN A hA
  obtain ⟨A', a, b, c⟩ := h _ hA
  have aux_sym_6707 := AuxNs6879.aux_lem_1339 (X := fun K => u K * w K) fun K hK => by
    rw [map_mul]; exact mul_eq_one_comm.1 (by simpa using aux_iff_lem_1224.1 (hw K hK))
  obtain ⟨K₁, p1, h1⟩ := (c.mul (AuxNs6879.aux_sym_8341 w)).add (b.aux_lem_33492 aux_sym_6707) 1 one_pos
  obtain ⟨K₂, p2, h2⟩ := c N hN
  have p : 0 < K₁ * K₂ * N := by positivity
  obtain ⟨Z, e⟩ := h1 _ p ((Dvd.intro _ rfl).mul_right _)
  obtain ⟨Z', e'⟩ := h2 _ p ((Dvd.intro_left _ rfl).mul_right _)
  have k := aux_iff_lem_1224.1 (aux_sym_6375 N _ p (Dvd.intro_left _ rfl))
  generalize K₁ * K₂ * N = K at *
  have q : aux_decl_38 (aux_sym_345 A) = aux_sym_9701 A := eq_of_matrix_lem_377 A
  simp only [q, map_mul, Nat.cast_one, one_smul] at e e'
  have f : aux_sym_9701 (u K * A * w K - Z) = aux_decl_38 (A' K) := by
    rw [map_sub, map_mul, map_mul, show aux_sym_9701 Z = _ from e.symm]; noncomm_ring
  refine ⟨u K * A * w K - Z, (aux_lem_29068 ((eq_of_matrix_lem_377 _).trans f) : aux_sym_345 _ = _) ▸ a K, aux_iff_lem_1224.2 ?_⟩
  rw [← f, ← map_mul, ← map_mul] at e'
  rw [map_mul, map_mul, k, ← map_mul, ← map_mul]; exact aux_iff_lem_1224.1 (AuxNs6879.of_matrix_complex_lem_113 e')
theorem aux_lem_20457 {G : ℕ} {u : ℕ → AuxNs196 G ℤ} {U U' : Submodule ℚ (AuxNs196 G ℚ)} (h : AuxNs339 u U U') : AuxNs5964 (fun K => aux_sym_9701 (u K)) U U' := by
  intro A hA
  obtain ⟨D, A₀, hD, e⟩ := AuxNs6879.aux_lem_18546 A
  have : ∀ K, ∃ B, aux_sym_345 B ∈ U' ∧ (0 < K → AuxNs1940 K (u K * A₀) (B * u K)) := fun K => by
    rcases K.eq_zero_or_pos with rfl | hK
    · exact (h 1 one_pos A₀ (e ▸ U.smul_mem _ hA)).imp fun _ a => ⟨a.1, by simp⟩
    · exact (h K hK A₀ (e ▸ U.smul_mem _ hA)).imp fun _ a => ⟨a.1, fun _ => a.2⟩
  choose B aux_sym_8407 aux_sym_6691 using this
  have q : ∀ X : AuxNs196 G ℤ, aux_decl_38 ((D : ℚ)⁻¹ • aux_sym_345 X) = (D : ℂ)⁻¹ • aux_sym_9701 X := fun X => by
    rw [aux_eq_lem_5473, Rat.cast_inv, Rat.cast_natCast]; exact congrArg _ (eq_of_matrix_lem_377 X)
  refine ⟨fun K => (D : ℚ)⁻¹ • aux_sym_345 (B K), fun K => U'.smul_mem _ (aux_sym_8407 K), by simp only [q]; exact (AuxNs6879.aux_sym_8341 B).aux_decl_448 hD,
    ((AuxNs6879.aux_lem_5135 aux_sym_6691).aux_decl_448 hD).congr fun K _ => ?_⟩
  rw [← inv_smul_smul₀ (show (D : ℚ) ≠ 0 by exact_mod_cast hD.ne') A, ← e, q, q, AuxNs6879.aux_lem_4235, AuxNs6879.aux_lem_4235, smul_sub,
    mul_smul_comm, smul_mul_assoc]; rfl
theorem aux_lem_8939 {G : ℕ} {P Q : ℕ → AuxNs196 G ℂ} {α α' β β' : AuxNs196 G ℚ} (ha : α' * α = 1) (hb : β' * β = 1)
    (e : aux_sym_10453 fun K => Q K * aux_decl_38 α - aux_decl_38 β * P K) {U U' V V' : Set (AuxNs196 G ℚ)} (h : AuxNs5964 Q V V') (h1 : ∀ A ∈ U, α * A * α' ∈ V)
    (h2 : ∀ A ∈ V', β' * A * β ∈ U') : AuxNs5964 P U U' := fun A hA => by
  obtain ⟨A', a, b, c⟩ := h _ (h1 A hA)
  have ha' : aux_decl_38 α' * aux_decl_38 α = 1 := by rw [← aux_eq_lem_12289, ha, aux_eq_lem_8533]
  have hb' : ∀ z, aux_decl_38 β' * (aux_decl_38 β * z) = z := fun z => by rw [← mul_assoc, ← aux_eq_lem_12289, hb, aux_eq_lem_8533, one_mul]
  refine ⟨_, fun K => h2 _ (a K), by simp only [aux_eq_lem_12289]; exact ((of_matrix_lem_156 β').mul b).mul (of_matrix_lem_156 β),
    ((of_matrix_lem_156 β').aux_lem_33492 (((c.mul (of_matrix_lem_156 α)).aux_sym_60 (e.mul (of_matrix_lem_156 A))).add (b.aux_lem_33492 e))).congr fun K _ => ?_⟩
  simp only [aux_eq_lem_12289, mul_add, mul_sub, sub_mul, mul_assoc, ha', hb', mul_one]; abel
theorem aux_lem_10222 {G : ℕ} {u u' : ℕ → AuxNs196 G ℤ} {α β : AuxNs196 G ℚ} (h : aux_sym_5838 u u' α β) :
    aux_sym_10453 fun K => aux_sym_9701 (u' K) * aux_decl_38 α - aux_decl_38 β * aux_sym_9701 (u K) := by
  obtain ⟨D, A, B, hD, a, b, c⟩ := h
  refine ((AuxNs6879.aux_lem_5135 c).aux_decl_448 hD).congr fun K _ => ?_
  rw [AuxNs6879.aux_lem_4235, AuxNs6879.aux_lem_4235, show aux_sym_7331 A = (D : ℂ) • aux_decl_38 α from (eq_of_matrix_lem_377 A).symm.trans ((congrArg aux_decl_38 a).trans (aux_eq_lem_5473 _ _)),
    show aux_sym_7331 B = (D : ℂ) • aux_decl_38 β from (eq_of_matrix_lem_377 B).symm.trans ((congrArg aux_decl_38 b).trans (aux_eq_lem_5473 _ _)), mul_smul_comm,
    smul_mul_assoc, ← smul_sub, inv_smul_smul₀ (by exact_mod_cast hD.ne')]; rfl
def aux_sym_1508 (𝔥 : Lie g) : Submodule ℚ (AuxNs196 g ℚ) := Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = A * B - B * A}
theorem aux_sym_10098 {𝔥 : Lie g} {a : AuxNs196 g ℚ} (h : a ∈ aux_sym_1508 𝔥) : a ∈ 𝔥 :=
  (Submodule.span_le (p := 𝔥.toSubmodule)).2 (by rintro _ ⟨A, a, B, b, rfl⟩; exact 𝔥.lie_mem a b) h
theorem aux_eq_lem_9072 (aux_sym_3490 : aux_sym_1764) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) {𝒯 : Set (AuxNs196 g ℚ)} (h : ∀ X ∈ 𝒯, aux_sym_822 τ * toR X = toR X * aux_sym_822 τ) :
    ∀ a ∈ aux_sym_9078.aux_decl_364 τ, ∀ X ∈ 𝒯, a * X = X * a := fun a ha =>
  let ⟨𝔷, p, q⟩ := (aux_sym_3490 g).2.2.2.1 𝒯
  (p a).1 (((aux_sym_3490 g).2.2.2.2 τ hτ).2 𝔷 ((q _).2 h) ha)
theorem aux_lem_8985 (aux_sym_3490 : aux_sym_1764) (aux_sym_5655 : AuxNs5713) (aux_sym_421 : aux_sym_7320.AuxNs6370) (aux_sym_4629 : finrankDef_51) {τ τ' : aux_sym_3628 g} {u : ℕ → AuxNs196 g ℤ} (m : AuxNs1714 σ τ τ' u) :
    AuxNs5964 (fun K => aux_sym_9701 (u K)) (aux_sym_1508 (aux_sym_9078.aux_decl_364 τ)) (aux_sym_1508 (aux_sym_9078.aux_decl_364 τ')) := fun A hA => by
  obtain ⟨-, -, ⟨𝔩, H⟩, h, -⟩ := aux_sym_421 g τ m.src
  obtain ⟨h_step_24355, t', c, -, -, le, -⟩ := (aux_sym_4629 g σ τ τ' u m).2 𝔩 H.1
  obtain ⟨A', a, b⟩ := aux_lem_20457 (U := 𝔩.toSubmodule) (U' := h_step_24355.toSubmodule) c A ((Submodule.span_le (p := 𝔩.toSubmodule)).2 (by
    rintro _ ⟨X, x, Y, y, rfl⟩
    obtain ⟨X', x1, aux_sym_9368⟩ := h 𝔩 H X x
    obtain ⟨Y', aux_sym_2778, y2⟩ := h 𝔩 H Y y
    have e1 := aux_eq_lem_9072 aux_sym_3490 m.src (𝒯 := {X - X'}) (by simpa using aux_sym_9368) Y y _ rfl
    have e2 := aux_eq_lem_9072 aux_sym_3490 m.src (𝒯 := {Y - Y'}) (by simpa using y2) X' (H.2.1 x1) _ rfl
    rw [show X * Y - Y * X = X' * Y' - Y' * X' by linear_combination (norm := noncomm_ring) e2 - e1]
    exact 𝔩.lie_mem x1 aux_sym_2778) hA)
  refine ⟨A', fun K => Submodule.span_mono ?_ (((aux_sym_5655 g h_step_24355 τ').2 t').2.1 _ (a K)), b⟩
  rintro _ ⟨X, x, Y, y, e⟩
  exact ⟨X, le H.2.1 x, Y, le H.2.1 y, e⟩
variable {𝔥 : Lie g} {B : Submodule ℚ (aux_sym_8656 g r ℚ)} {L₀ 𝔲 : Sub r}
theorem aux_iff_lem_40 (m1 : auxDef_11792) (t : AuxNs2322 𝔥 B L₀) {c a v S} : aux_sym_241 c a v S ∈ mk true 𝔥 B L₀ ↔ a ∈ 𝔥 ∧ v ∈ B ∧ S ∈ L₀ := by
  rw [((m1 g r).2.2.2 true 𝔥 B L₀ t).1]
  refine ⟨fun ⟨c', _, a', x, v', y, S', z, e⟩ => ?_, fun ⟨x, y, z⟩ => ⟨c, by simp, a, x, v, y, S, z, rfl⟩⟩
  obtain ⟨-, rfl, rfl, rfl⟩ := ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.1.1 e
  exact ⟨x, y, z⟩
theorem aux_iff_lem_1294 (m1 : auxDef_11792) (t : AuxNs2322 𝔥 B L₀) {A} :
    A ∈ aux_sym_216 (mk true 𝔥 B L₀) ↔ ∃ c, ∃ a ∈ aux_sym_1508 𝔥, ∃ v ∈ B, ∃ S ∈ L₀, A = aux_sym_241 c a v S := by
  have p : ∀ c a (v : aux_sym_8656 g r ℚ) S, aux_sym_8626 (aux_sym_241 c a v S) = a := fun c a v S => ((m1 g r).1 ℚ c c 0 a a v v S S).2.2.1
  have q : ∀ c c' a a' (v v' : aux_sym_8656 g r ℚ) S S', a ∈ 𝔥 → a' ∈ 𝔥 →
      aux_sym_8626 (aux_sym_241 c a v S * aux_sym_241 c' a' v' S' - aux_sym_241 c' a' v' S' * aux_sym_241 c a v S) = a * a' - a' * a := fun c c' a a' v v' S S' x y => by
    rw [((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2 (t.1 a x) (t.1 a' y), p]
  have h := ((m1 g r).2.2.2 true 𝔥 B L₀ t).1
  have e : {C | ∃ A ∈ mk true 𝔥 B L₀, ∃ A' ∈ mk true 𝔥 B L₀, C = aux_sym_8626 (A * A' - A' * A)} =
      {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = A * B - B * A} := by
    refine Set.ext fun C => ⟨fun ⟨X, x, Y, y, e⟩ => ?_, fun ⟨a, x, b, y, e⟩ => ⟨aux_sym_241 0 a 0 0,
      (aux_iff_lem_40 m1 t).2 ⟨x, zero_mem _, zero_mem _⟩, aux_sym_241 0 b 0 0, (aux_iff_lem_40 m1 t).2 ⟨y, zero_mem _, zero_mem _⟩,
      e.trans (q _ _ _ _ _ _ _ _ x y).symm⟩⟩
    obtain ⟨c, -, a, x', v, -, S, -, rfl⟩ := (h X).1 x
    obtain ⟨c', -, a', y', v', -, S', -, rfl⟩ := (h Y).1 y
    exact ⟨a, x', a', y', e.trans (q _ _ _ _ _ _ _ _ x' y')⟩
  rw [aux_sym_216, e]
  refine ⟨fun ⟨x, y⟩ => ?_, ?_⟩
  · obtain ⟨c, -, a, -, v, aux_sym_6589, S, hS, rfl⟩ := (h A).1 x
    exact ⟨c, a, p c a v S ▸ y, v, aux_sym_6589, S, hS, rfl⟩
  · rintro ⟨c, a, x, v, y, S, z, rfl⟩
    exact ⟨(aux_iff_lem_40 m1 t).2 ⟨aux_sym_10098 x, y, z⟩, (p c a v S).symm ▸ x⟩
def AuxStruct242 (𝔲 : Sub r) (T : aux_sym_3628 (g + r)) (B : Submodule ℚ (aux_sym_8656 g r ℚ)) (L₀ : Sub r) : Prop :=
  AuxNs2322 (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) B L₀ ∧ 𝔲 ≤ L₀ ∧ aux_sym_4028 T ∈ aux_sym_9204 ℝ B ∧ aux_sym_9323 T ∈ aux_sym_9204 ℂ L₀
theorem aux_lem_19054 (aux_sym_3490 : aux_sym_1764) (m1 : auxDef_11792) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_6905 : finrankComplexDef_5) (hT : T ∈ aux_sym_10858 g r) (s : AuxStruct242 𝔲 T B L₀) :
    aux_sym_2974 𝔲 T ≤ mk true (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) B L₀ ∧ 2 * aux_sym_5355 (mk true (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) B L₀) T =
      2 * sd (aux_sym_358 T) + Module.finrank ℚ B + 2 * Module.finrank ℚ L₀ := by
  have a := ((aux_sym_6905 g r T hT).2.1 _ B L₀ s.1).1.2 ⟨((aux_sym_3490 g).2.2.2.2 _ hT.2).1, s.2.2⟩
  obtain ⟨-, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ B L₀ s.1
  refine ⟨sup_le (((aux_sym_8362 g r).2.2 T hT).2.1 _ a.2.2) fun A hA => ?_, ?_⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (aux_iff_lem_40 m1 s.1).2 ⟨zero_mem _, zero_mem _, s.2.1 hS⟩
  · have := (((aux_sym_6905 g r T hT).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _
      ((aux_iff_lem_40 m1 s.1).2 ⟨zero_mem _, zero_mem _, zero_mem _⟩))).2.2.2 (((aux_sym_8362 g r).2.2 T hT).2.2.1 _ a).1).2.2
    rwa [e0, e1, e2] at this
theorem aux_sym_16 (aux_sym_3490 : aux_sym_1764) (m1 : auxDef_11792) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_6905 : finrankComplexDef_5) (hT : T ∈ aux_sym_10858 g r) (hu : ∀ S ∈ 𝔲, S.IsSymm)
    (w : aux_sym_237 g r ∈ aux_decl_364 T) : ∃ B L₀, AuxStruct242 𝔲 T B L₀ ∧ aux_sym_2974 𝔲 T = mk true (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) B L₀ := by
  have a := (((aux_sym_8362 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  have w' : aux_sym_237 g r ∈ aux_sym_2974 𝔲 T := (le_sup_left : aux_decl_364 T ≤ aux_sym_2974 𝔲 T) w
  obtain ⟨t, -, e, -⟩ := (aux_sym_6905 g r T hT).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _ w')
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := ((aux_sym_6905 g r T hT).2.1 _ _ _ t).1.1 (e w' ▸ a)
  have le := ((aux_sym_3490 g).2.2.2.2 _ aux_sym_8407.1).2 _ aux_sym_8407.2.2
  have s : AuxStruct242 𝔲 T (aux_decl_233 (aux_sym_2974 𝔲 T)) (aux_decl_287 (aux_sym_2974 𝔲 T)) := ⟨⟨fun A h => t.1 A (le h), t.2.1, fun x h => t.2.2.1 x (le h), t.2.2.2⟩,
    fun S h => Submodule.subset_span ((le_sup_right : aux_decl_215 g 𝔲 ≤ aux_sym_2974 𝔲 T) (((m1 g r).2.2.1 𝔲 _).2 ⟨S, h, rfl⟩)), aux_sym_6691⟩
  refine ⟨_, _, s, le_antisymm (aux_lem_19054 aux_sym_3490 m1 aux_sym_8362 aux_sym_6905 hT s).1 fun A h => (e w').ge ?_⟩
  obtain ⟨c, -, x, hx, v, aux_sym_6589, S, hS, rfl⟩ := (((m1 g r).2.2.2 true _ _ _ s.1).1 A).1 h
  exact (aux_iff_lem_40 m1 t).2 ⟨le hx, aux_sym_6589, hS⟩
theorem aux_lem_5814 (aux_sym_1112 : auxDef_12460) (b : aux_sym_8656 g r ℚ) {c : AuxNs4330 r ℚ} (hc : c.IsSymm) : aux_decl_405 (aux_sym_175 1 b c) :=
  (((aux_sym_1112 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
theorem aux_eq_lem_9145 {α : AuxNs196 (g + r) ℚ} (h : aux_decl_405 α) : α⁻¹ * α = 1 ∧ α * α⁻¹ = 1 :=
  ⟨nonsing_inv_mul _ (SymplecticGroup.symplectic_det h.1), mul_nonsing_inv _ (SymplecticGroup.symplectic_det h.1)⟩
theorem aux_lem_29508 (aux_sym_1112 : auxDef_12460) (b : aux_sym_8656 g r ℚ) (c : AuxNs4330 r ℚ) (t : ℚ) {a : AuxNs196 g ℚ} (ha : aux_sym_2941 a) (v S) : aux_sym_175 1 b c * aux_sym_241 t a v S =
    aux_sym_241 t a (v - a * b + t • b) (S + aux_sym_6869 b v - (2 : ℚ)⁻¹ • aux_sym_6869 b (a * b) + (2 * t) • c) * aux_sym_175 1 b c := by
  simpa only [inv_one, one_mul, mul_one, Matrix.one_mul] using (((aux_sym_1112 g r).1 ℚ).2.2 1 (one_mem _) b c).2.2 t a v S ha
theorem aux_sym_21 (aux_sym_1247 : AuxNs459) (aux_sym_3490 : aux_sym_1764) (aux_sym_6849 : aux_sym_11004) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5)
    (hT : T ∈ aux_sym_10858 g r) (hu : ∀ S ∈ 𝔲, S.IsSymm) (s : AuxStruct242 𝔲 T B L₀)
    (h : aux_sym_5355 (mk true (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) B L₀) T ≤ aux_sym_5355 (aux_sym_2974 𝔲 T) T) : aux_sym_2974 𝔲 T = mk true (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) B L₀ := by
  obtain ⟨b, c, hc, w⟩ := (aux_sym_6905 g r T hT).1
  obtain ⟨a1, a2, -⟩ := aux_eq_lem_13894 aux_sym_1247 aux_sym_9946 hT (one_mem _) b hc
  rw [((aux_sym_1247 g).2.2.1 _).1] at a2
  obtain ⟨B₁, L₁, s₁, e⟩ := aux_sym_16 aux_sym_3490 m1 aux_sym_8362 aux_sym_6905 a1 hu w
  obtain ⟨-, -, c1, c2⟩ := aux_sym_4723 g r _ (aux_lem_5814 aux_sym_1112 b hc)
  obtain ⟨d1, d2⟩ := aux_lem_19054 aux_sym_3490 m1 aux_sym_8362 aux_sym_6905 hT s
  have d3 := (aux_lem_19054 aux_sym_3490 m1 aux_sym_8362 aux_sym_6905 a1 s₁).2
  rw [← e, ((c2 _ _ (c1 𝔲 T hT)).2.2 T hT).2.2.2, a2] at d3
  have f : ∀ v ∈ B₁, ∀ S ∈ L₁, v ∈ B ∧ S - aux_sym_6869 b v ∈ L₀ := fun v aux_sym_6589 S hS => ((aux_iff_lem_40 m1 s.1 (c := 0) (a := 0)).1
    (d1 ((c1 𝔲 T hT _).2 (by
      rw [aux_lem_29508 aux_sym_1112 b c 0 (by simp [aux_sym_2941]), mul_assoc, (aux_eq_lem_9145 (aux_lem_5814 aux_sym_1112 b hc)).2, mul_one, e]
      exact (aux_iff_lem_40 m1 s₁.1).2 ⟨zero_mem _, by simpa using aux_sym_6589, by simpa [aux_sym_6869] using hS⟩)))).2
  have f1 : B₁ ≤ B := fun v aux_sym_6589 => (f v aux_sym_6589 0 (zero_mem _)).1
  have f2 : L₁ ≤ L₀ := fun S hS => by simpa [aux_sym_6869] using (f 0 (zero_mem _) S hS).2
  have r1 := Submodule.finrank_mono f1
  have r2 := Submodule.finrank_mono f2
  rw [Submodule.eq_of_le_of_finrank_le f1 (by omega), Submodule.eq_of_le_of_finrank_le f2 (by omega), a2] at e
  have := ((aux_sym_6849 _ _ (aux_lem_5814 aux_sym_1112 b hc).1).2.2 _ _ (c1 𝔲 T hT)).1
  rw [e] at this
  exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le d1 this.le)

end aux_sym_2832.G
