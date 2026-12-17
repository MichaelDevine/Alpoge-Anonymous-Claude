import Proofs.Topology.ZmodPrimeFilter12
import Proofs.Finset.SubgroupNnrealFinset

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs6392

section Cone
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem aux_eq_lem_12972 (x y : X) : aux_sym_6129 x (x ⊞₂ y) = aux_sym_2804 x ^ 2 + aux_sym_6129 x y := by
  rw [aux_sym_6129, aux_eq_lem_15214, dist_eq_lem_127, aux_sym_6129]; ring

theorem dist_nnreal_eq_lem (x y : X) : dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  rw [dist_lem, dist_lem x y, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876 (x ⊞₂ y) x, aux_eq_lem_12972]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {Γ Δ : Type}

theorem aux_eq_lem_48 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : AuxNs3846 a) (hb : AuxNs3846 b)
    (hab : AuxNs3846 (a ⊞₂ b)) (fa : aux_sym_34 Z a) (fb : aux_sym_34 Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b}) (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : aux_sym_34 Z' y) (hy' : aux_sym_34 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') = aux_sym_6129 x x' + aux_sym_6129 y y' := by
  obtain ⟨B, hB, hB'⟩ := h.aux_lem_17258
  have flat := nnreal_eq_lem_69 a b
  refine (dist_eq_lem_41 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.aux_sym_90 hB') (hy'.aux_sym_90 hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨aux_lem_1820 ha hb hab (fun q hq => ⟨ha.aux_sym_6021 (fa.aux_sym_6757 h.1) hq, hb.aux_sym_6021 (fb.aux_sym_6757 h.1) hq⟩) c d,
    (aux_sym_6925 B).1.box _ ((aux_sym_6925 B).1.smul c _ (fa.on hB)) _ ((aux_sym_6925 B).1.smul d _ (fb.on hB))⟩
end Span

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n j : ℕ} {η l : ℝ}

omit [Fact p.Prime] in
theorem of_zmod_lem_184 {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    AuxNs2909 (aux_sym_352 (fun ω => -E₂ ω) (aux_decl_292 E₁ E₂ 0)) := by
  have := aux_sym_1069.aux_lem_17925 h
    { toFun := fun q => (-q.2, q.1), invFun := fun q => (q.2, -q.1),
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  convert this using 1
  funext ω
  simp [aux_decl_292, aux_sym_352]

theorem aux_lem_27952 {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    AuxNs2909 (aux_sym_352 E₂ (aux_decl_292 E₁ E₂ (-1))) ∧ AuxNs2909 (aux_sym_352 (aux_decl_292 E₁ E₂ 0) (aux_decl_292 E₁ E₂ (-1))) := by
  obtain ⟨h_step_51756, aux_sym_2424, ind⟩ := aux_sym_3104.1 (aux_sym_5838.aux_lem_31063 h (-1))
  obtain ⟨aux_sym_9707, indA⟩ := AuxNs6234.shift aux_sym_2424 ind.symm fun c => c
  have e : (fun ω => E₂ ω + aux_decl_292 E₁ E₂ (-1) ω) = aux_decl_292 E₁ E₂ 0 := funext fun ω => by simp [aux_decl_292]
  rw [e] at aux_sym_9707 indA
  exact ⟨aux_sym_3104.2 ⟨aux_sym_2424, h_step_51756, ind.symm⟩, aux_sym_3104.2 ⟨aux_sym_9707, h_step_51756, indA⟩⟩

variable (T : AuxStruct14 W n l η)

theorem of_zmod_lem_245 (hj : j < n) (hle : Le (T.G j) (T.G (j + 1)))
    (hU : AuxStruct273 fun E => T.G (j + 1) E ⊞₂ T.G j E)
    (h_step_27764 : Le (fun E => T.G (j + 1) E ⊞₂ T.G j E) fun E => T.G (j + 1) E ⊞₂ T.G j E)
    {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (σ : ℤ) :
    aux_sym_215 T j E₁ E₂ 0 ⊞₂ aux_sym_215 T j E₁ E₂ (-1) =
      aux_sym_2232 η l • ((T.G (j + 1) (aux_decl_292 E₁ E₂ σ) ⊞₂ T.G j (aux_decl_292 E₁ E₂ σ)) ⊞₂ (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
  set U : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F := fun E => T.G (j + 1) E ⊞₂ T.G j E
  set A := aux_decl_292 E₁ E₂ 0
  set B := aux_decl_292 E₁ E₂ (-1)
  obtain ⟨h_step_21099, hAB⟩ := aux_lem_27952 hE
  obtain ⟨u₁, aux_sym_2424, -⟩ := aux_sym_3104.1 hE
  obtain ⟨aux_sym_9707, h_step_51756, h_step_43612⟩ := aux_sym_3104.1 hAB
  have h₀ : T.G (j + 1) A ⊞₂ T.G j E₂ = T.G (j + 1) A ⊞₂ T.G j B := by
    have := hle _ _ (of_zmod_lem_184 hE)
    rw [T.fld_879 j hj.le E₂ aux_sym_2424] at this
    rw [aux_sym_7494, ← this, aux_sym_7494]
    congr 2
    funext ω
    simp [B, aux_decl_292]; ring
  have h₁ : T.G (j + 1) B ⊞₂ T.G j E₂ = T.G (j + 1) B ⊞₂ T.G j A := by
    have := hle _ _ h_step_21099
    rw [aux_sym_7494, ← this, aux_sym_7494]
    congr 2
    funext ω
    simp [A, aux_decl_292]
  have h₂ := (dist_eq_lem_155 h_step_43612 ((T.aux_sym_10068 (j + 1) hj).aux_sym_3123 A aux_sym_9707) ((T.aux_sym_10068 j hj.le).aux_sym_3123 A aux_sym_9707) (hU.aux_sym_3123 A aux_sym_9707)
    ((T.aux_sym_10068 (j + 1) hj).eqv.aux_sym_35 aux_sym_9707) ((T.aux_sym_10068 j hj.le).eqv.aux_sym_35 aux_sym_9707) ((T.aux_sym_10068 j hj.le).eqv.aux_sym_35 h_step_51756)
    ((T.aux_sym_10068 (j + 1) hj).eqv.aux_sym_35 h_step_51756)).2.2
  have h₃ : U A ⊞₂ U B = U E₂ ⊞₂ U B := by
    rw [← h_step_27764 _ _ h_step_21099]
    congr 2
    funext ω
    simp [A, aux_decl_292]
  have step : ∀ t : ℤ, U (aux_decl_292 E₁ E₂ (t + 1)) ⊞₂ U E₂ = U (aux_decl_292 E₁ E₂ t) ⊞₂ U E₂ := fun t => by
    rw [← h_step_27764 _ _ (aux_sym_5838.aux_lem_31063 hE t)]
    congr 2
    funext ω
    simp [aux_decl_292]; ring
  have shift : ∀ m : ℤ, U (aux_decl_292 E₁ E₂ (σ + m)) ⊞₂ U E₂ = U (aux_decl_292 E₁ E₂ σ) ⊞₂ U E₂ := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← add_assoc, step, ih]
    | pred m ih => rw [← ih, ← step, show σ + (-(m : ℤ) - 1) + 1 = σ + -(m : ℤ) by ring]
  have hσ := shift (-1 - σ)
  rw [add_sub_cancel] at hσ
  simp only [aux_sym_215, AuxNs284.aux_sym_5829, AuxNs284.aux_eq_lem_15336]
  rw [← aux_sym_7451, h₀, h₁, aux_sym_7494 (T.G (j + 1) B), h₂, aux_sym_7494 (T.G j B)]
  change aux_sym_2232 η l • (U A ⊞₂ U B) = aux_sym_2232 η l • (U (aux_decl_292 E₁ E₂ σ) ⊞₂ U E₂)
  rw [h₃, aux_sym_7494, hσ]
end Tower

end AuxNs6392

theorem aux_lem_31407 : AuxNs6392 := by
  unfold AuxNs6392 zmodPrimeDistDef_2
  intro cons p _ _ aux_sym_1473 n j η l S E₁ E₂ σ aux_sym_5649 h_step_40769 hj hE
  obtain ⟨hle, hU, h_step_27764⟩ := cons S aux_sym_5649 h_step_40769 hj
  obtain ⟨h_step_54936, aux_sym_2424, iL⟩ := aux_sym_3104.1 (aux_sym_5838.aux_lem_31063 hE σ)
  rw [AuxNs6392.of_zmod_lem_245 S.T hj hle hU h_step_27764 hE σ]
  simp only [aux_sym_215, AuxNs284.aux_sym_5829, AuxNs284.aux_eq_lem_15336]
  have hlo : 0 ≤ lo η l := by
    rw [lo]; nlinarith [aux_sym_5649.aux_sym_2271, aux_sym_5649.aux_sym_1247, aux_sym_5649.aux_sym_5940]
  have hw : 0 ≤ aux_sym_197 η := by linarith [aux_sym_5649.aux_sym_5122.1, aux_sym_5649.aux_sym_5940]
  have hN : ((aux_sym_2232 η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ hlo
  have aux_sym_2268 := (S.T.fld_2418 (j + 1) hj _ h_step_54936).1
  have nb := (S.T.fld_2418 j hj.le _ h_step_54936).1
  have n₀ := (S.T.fld_2418 j hj.le _ aux_sym_2424).1
  have n₁ := (S.T.fld_2418 (j + 1) hj _ aux_sym_2424).1
  have h_step_32913 : dist (S.T.G j (aux_decl_292 E₁ E₂ σ)) (S.T.G (j + 1) (aux_decl_292 E₁ E₂ σ)) ^ 2 = aux_sym_197 η := by
    simpa [auxDef_3367] using (S.T.aux_sym_8891 j hj 0 ⟨le_rfl, zero_le_one⟩ _ h_step_54936).2.2
  have d₀ : dist (S.T.G j E₂) (S.T.G (j + 1) E₂) ^ 2 = aux_sym_197 η := by
    simpa [auxDef_3367] using (S.T.aux_sym_8891 j hj 0 ⟨le_rfl, zero_le_one⟩ _ aux_sym_2424).2.2
  have span := fun x x' y y' : S.W.M.F => AuxNs6392.aux_eq_lem_48 (x := x) (x' := x') (y := y) (y' := y') iL ((S.T.aux_sym_10068 (j + 1) hj).aux_sym_3123 _ h_step_54936) ((S.T.aux_sym_10068 j hj.le).aux_sym_3123 _ h_step_54936)
    (hU.aux_sym_3123 _ h_step_54936) ((S.T.aux_sym_10068 (j + 1) hj).eqv.aux_sym_35 h_step_54936) ((S.T.aux_sym_10068 j hj.le).eqv.aux_sym_35 h_step_54936)
  have f₀ := (S.T.aux_sym_10068 j hj.le).eqv.aux_sym_35 aux_sym_2424
  have fU := hU.eqv.aux_sym_35 aux_sym_2424
  have hq : aux_decl_890 η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * aux_sym_197 η) := by
    rw [aux_decl_890, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [aux_sym_3973, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, AuxNs6392.aux_eq_lem_12972,
      aux_sym_7494 (S.T.G (j + 1) E₂), AuxNs6392.aux_eq_lem_12972, aux_sym_6129, aux_sym_6129, hN, hq, aux_sym_2268, nb, n₀, n₁, dist_comm, h_step_32913, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (aux_sym_2232 η l), mul_comm (2 : ℝ≥0), ← smul_smul, aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_7451, mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((aux_lem_5172 E₂).1.smul 2 _ f₀)).1, AuxNs6392.dist_nnreal_eq_lem,
      aux_sym_7494 (S.T.G (j + 1) E₂), AuxNs6392.dist_nnreal_eq_lem, hN, dist_comm, h_step_32913, d₀]
    ring
end aux_sym_5167.E.AuxNs6720
