import Proofs.NumberField.NumberFieldMvpolyMatrixDefs6
import Proofs.Polynomial.PolyMatrixDetLe5
import Proofs.Matrix.MatrixDetLinearMapEq14

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open AuxNs2092.K Matrix Complex AuxNs4304 AuxNs2315 aux_sym_5167.V.aux_sym_7037

namespace AuxNs3253

variable {g M : ℕ} {δ : Type}

structure AuxNs446 (g M : ℕ) (δ : Type) where
  sub : AuxNs312 g M
  perm : Equiv.Perm δ
  phase : δ → ℂ
  aux_sym_757 : ∀ j, phase j ^ (4 * M ^ 2) = 1

def AuxNs446.aux_sym_9908 (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (k : ℕ) (t : AuxNs446 g M δ)
    (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ matrixComplexDef_138 M Ω = c • t.sub.null W ∧
    ∀ j, Φ Ω j ^ 4 = c ^ (4 * k) * (t.phase j * Φ W (t.perm j)) ^ 4

def AuxNs446.AuxNs90 (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (k : ℕ) (t : AuxNs446 g M δ) : Prop :=
  (∀ Ω, aux_sym_4990 Ω → ∃ W, aux_sym_4990 W ∧ t.aux_sym_9908 Φ k Ω W) ∧ ∀ W, aux_sym_4990 W → ∃ Ω, aux_sym_4990 Ω ∧ t.aux_sym_9908 Φ k Ω W

def AuxNs446.aux_sym_42 (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (n : ℕ) (t : AuxNs446 g M δ)
    (W : Matrix (Fin g) (Fin g) ℂ) (j : δ) : ℂ :=
  (t.phase j * ((n : ℂ) * Φ W (t.perm j))) ^ 4

def AuxNs446.aux_sym_169 : AuxNs446 g M δ :=
  ⟨⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩, Equiv.refl δ, fun _ => 1,
    fun _ => one_pow _⟩

def AuxNs446.trans (r s : AuxNs446 g M δ) : AuxNs446 g M δ :=
  ⟨⟨s.sub.map ∘ r.sub.map, fun b => r.sub.phase b * s.sub.phase (r.sub.map b), s.sub.surjective.comp r.sub.surjective,
    fun b => by rw [mul_pow, r.sub.aux_sym_757, s.sub.aux_sym_757, one_mul], fun χ h => s.sub.aux_sym_6206 _ (r.sub.aux_sym_6206 χ h)⟩,
    r.perm.trans s.perm, fun j => r.phase j * s.phase (r.perm j),
    fun j => by rw [mul_pow, r.aux_sym_757, s.aux_sym_757, one_mul]⟩

variable {Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ} {k : ℕ}

theorem AuxNs446.eq_of_matrix_complex_lem_71 (W : Matrix (Fin g) (Fin g) ℂ) :
    (AuxNs446.aux_sym_169 : AuxNs446 g M δ).sub.null W = matrixComplexDef_138 M W :=
  funext fun _ => one_mul _

theorem AuxNs446.of_matrix_complex_lem_26 (Ω : Matrix (Fin g) (Fin g) ℂ) : (AuxNs446.aux_sym_169 : AuxNs446 g M δ).aux_sym_9908 Φ k Ω Ω :=
  ⟨1, one_ne_zero, by rw [AuxNs446.eq_of_matrix_complex_lem_71, one_smul], fun j => by simp [AuxNs446.aux_sym_169]⟩

theorem AuxNs446.aux_lem_2716 : (AuxNs446.aux_sym_169 : AuxNs446 g M δ).AuxNs90 Φ k :=
  ⟨fun Ω h_step_54887 => ⟨Ω, h_step_54887, AuxNs446.of_matrix_complex_lem_26 Ω⟩, fun Ω h_step_54887 => ⟨Ω, h_step_54887, AuxNs446.of_matrix_complex_lem_26 Ω⟩⟩

theorem AuxNs446.aux_sym_9908.trans {r s : AuxNs446 g M δ} {Ω W Z : Matrix (Fin g) (Fin g) ℂ}
    (hr : r.aux_sym_9908 Φ k Ω W) (hs : s.aux_sym_9908 Φ k W Z) : (r.trans s).aux_sym_9908 Φ k Ω Z := by
  obtain ⟨c, c0, h₁, h₂⟩ := hr
  obtain ⟨d, d0, k₁, k₂⟩ := hs
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, fun j => ?_⟩
  · simp only [h₁, Pi.smul_apply, AuxNs312.null, k₁, smul_eq_mul, Function.comp_apply, AuxNs446.trans]
    ring
  · rw [h₂ j, mul_pow _ (Φ W _), k₂]
    simp only [AuxNs446.trans, Equiv.trans_apply]
    ring

theorem aux_lem_24495 (hΦ : complexDef_379 M Φ k) (T : AuxNs393 (Fin g)) :
    ∃ t : AuxNs446 g M δ, ∀ Ω W κ, aux_sym_4990 Ω → aux_sym_4990 W → T.AuxNs4634 Ω W κ → t.aux_sym_9908 Φ k Ω W := by
  obtain ⟨s, π, ζ, hζ, h⟩ := hΦ T
  exact ⟨⟨s, π, ζ, hζ⟩, fun Ω W κ h_step_54887 hW hT => ⟨κ, hT.1, (h Ω W κ h_step_54887 hW hT).1, (h Ω W κ h_step_54887 hW hT).2⟩⟩

theorem exists_of_matrix_complex_lem_5 (hΦ : complexDef_379 M Φ k) {Ω W : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω)
    (c : Relation.ReflTransGen AuxNs4304.AuxNs57 Ω W) : ∃ t : AuxNs446 g M δ, t.AuxNs90 Φ k ∧ t.aux_sym_9908 Φ k Ω W := by
  induction c with
  | refl => exact ⟨AuxNs446.aux_sym_169, AuxNs446.aux_lem_2716, AuxNs446.of_matrix_complex_lem_26 _⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := AuxNs4304.AuxNs57.matrix_complex_eq_lem_49 st
    obtain ⟨s, hs⟩ := aux_lem_24495 hΦ T
    have key (Z) (aux_sym_5944 : aux_sym_4990 Z) : s.aux_sym_9908 Φ k Z (f Z) :=
      (hf Z aux_sym_5944).2.2.elim fun κ hκ => hs _ _ κ aux_sym_5944 (hf Z aux_sym_5944).1 hκ
    refine ⟨r.trans s, ⟨fun X hX => ?_, fun Z aux_sym_5944 => ?_⟩, r₂.trans (key _ (aux_lem_30932 c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, e.trans (key Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z aux_sym_5944).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, e.trans (key Y hY)⟩

theorem aux_lem_17 {t t' : AuxNs446 g M δ} {Ω W Z : Matrix (Fin g) (Fin g) ℂ} (ht : t.aux_sym_9908 Φ k Ω W)
    (ht' : t'.aux_sym_9908 Φ k Ω Z) (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ t.sub.null W = c • t'.sub.null Z ∧
      t.aux_sym_42 Φ n W = c ^ (4 * k) • t'.aux_sym_42 Φ n Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := ht
  obtain ⟨d, hd, k₁, k₂⟩ := ht'
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, funext fun j => ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · have e := (h₂ j).symm.trans (k₂ j)
    have c0 : c ^ (4 * k) ≠ 0 := pow_ne_zero _ hc
    simp only [AuxNs446.aux_sym_42, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ c0
    calc c ^ (4 * k) * (t.phase j * ((n : ℂ) * Φ W (t.perm j))) ^ 4
        = (n : ℂ) ^ 4 * (c ^ (4 * k) * (t.phase j * Φ W (t.perm j)) ^ 4) := by ring
      _ = (n : ℂ) ^ 4 * (d ^ (4 * k) * (t'.phase j * Φ Z (t'.perm j)) ^ 4) := by rw [e]
      _ = c ^ (4 * k) * ((c⁻¹ * d) ^ (4 * k) * (t'.phase j * ((n : ℂ) * Φ Z (t'.perm j))) ^ 4) := by
        rw [mul_pow c⁻¹, inv_pow]
        field_simp

private theorem norm_eq_lem_24 (hM : M ≠ 0) (s : AuxNs312 g M) (b c : aux_sym_6119 (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖complexDef_561 c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.aux_sym_757 b) (by positivity), norm_eq_one_of_pow_eq_one (aux_eq_lem_14490 c) (by positivity)⟩

private theorem norm_eq_lem_132 (hM : M ≠ 0) (s : AuxNs312 g M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω)
    (b : aux_sym_6119 (Fin g) M) : ‖s.null Ω b‖ = ‖aux_sym_4578 Ω (aux_sym_283 (s.map b))‖ := by
  rw [AuxNs312.null, aux_eq_lem_6215 h.1, norm_mul, norm_mul, (norm_eq_lem_24 hM s b b).1,
    (norm_eq_lem_24 hM s b _).2, one_mul, one_mul]

private theorem aux_lem_15623 (hM : M ≠ 0) (b : aux_sym_6119 (Fin g) M) : IsOfFinOrder (complexDef_561 b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, aux_eq_lem_14490 b⟩

private theorem aux_lem_30039 (hM : M ≠ 0) (s : AuxNs312 g M) (b : aux_sym_6119 (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.aux_sym_757 b⟩

private theorem aux_sym_5335 (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
  rw [Sym2.card, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

private theorem aux_sym_9383 (hM : M ≠ 0) (s : AuxNs312 g M) (b : aux_sym_6119 (Fin g) M) :
    AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} (2 * g + 2) fun ξ => s.null (aux_decl_145 M ξ) b :=
  (((aux_lem_2177 g M (s.map b) none).aux_lem_195 (aux_lem_15623 hM (s.map b))).aux_lem_195
    (aux_lem_30039 hM s b)).congr fun ξ hξ => by
      rw [AuxNs312.null, aux_eq_lem_6215 hξ.1, aux_eq_lem_12187 hξ.1, Option.elim_none, one_mul]

private theorem norm_le_of_complex_lem_45 (hM : M ≠ 0) (s : AuxNs312 g M) {ξ : Sym2 (Fin g) → ℂ}
    (h : AuxNs734 (1 / (4 * (g + 1).factorial : ℕ)) (aux_decl_145 M ξ)) (b : aux_sym_6119 (Fin g) M) :
    ‖s.null (aux_decl_145 M ξ) b‖ ≤ (12 ^ (4 * (g + 1).factorial * g) : ℕ) := by
  have aux_sym_7579 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have k := h.aux_sym_178 (by positivity)
  generalize aux_decl_145 M ξ = Ω at h k ⊢
  rw [norm_eq_lem_132 hM _ k, ← aux_eq_lem_4925 k.1]
  exact (norm_le_of_option_lem_2 aux_sym_7579 h _ _).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])

private theorem aux_sym_9126 (hM : M ≠ 0) (t : AuxNs446 g M δ) (j : δ) : ‖t.phase j‖ = 1 :=
  norm_eq_one_of_pow_eq_one (t.aux_sym_757 j) (by positivity)

private theorem complex_norm_eq_of_matrix_lem_2 (hM : M ≠ 0) (t : AuxNs446 g M δ) (n : ℕ) (W : Matrix (Fin g) (Fin g) ℂ) (j : δ) :
    ‖t.aux_sym_42 Φ n W j‖ = ‖(n : ℂ) * Φ W (t.perm j)‖ ^ 4 := by
  rw [AuxNs446.aux_sym_42, norm_pow, norm_mul (t.phase j), aux_sym_9126 hM, one_mul]

private theorem aux_lem_1776 [Fintype δ] {n A : ℕ} (hM : M ≠ 0) (hs : aux_decl_627 M Φ n A) (t : AuxNs446 g M δ)
    (j : δ) : AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} (4 * (A + Fintype.card (Sym2 (Fin g)))) fun ξ =>
      t.aux_sym_42 Φ n (aux_decl_145 M ξ) j :=
  ((hs.aux_sym_1989 (t.perm j)).aux_lem_195
    (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, t.aux_sym_757 j⟩)).pow 4

private theorem aux_sym_3852 [Fintype δ] (hM : M ≠ 0) (p : AuxNs446 g M δ → Prop) :
    Finite {t // p t} ∧ Nat.card {t // p t} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) *
      (Fintype.card δ ^ Fintype.card δ * (4 * M ^ 2) ^ Fintype.card δ) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {t // p t} → (aux_sym_6119 (Fin g) M → aux_sym_6119 (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) × (δ → δ) ×
      (δ → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) := fun t =>
    (fun b => (t.1.sub.map b, ⟨t.1.sub.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (t.1.sub.aux_sym_757 b)⟩),
      t.1.perm, fun j => ⟨t.1.phase j, (Polynomial.mem_nthRootsFinset h 1).2 (t.1.aux_sym_757 j)⟩)
  have inj : Function.Injective f := by
    rintro ⟨⟨s, π, ζ, hζ⟩, _⟩ ⟨⟨s', π', ζ', hζ'⟩, _⟩ e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    have hs : s = s' := AuxNs312.ext (funext fun b => congrArg Prod.fst (congrFun e₁ b))
      (funext fun b => congrArg (·.2.1) (congrFun e₁ b))
    have hπ : π = π' := Equiv.ext (congrFun e₂)
    have hz : ζ = ζ' := funext fun j => congrArg Subtype.val (congrFun e₃ j)
    subst hs hπ hz
    rfl
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (aux_sym_6119 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have r : Nat.card (Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) ≤ 4 * M ^ 2 := by
    rw [Nat.card_eq_finsetCard]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  simp only [Nat.card_prod, Nat.card_fun, e, Nat.card_eq_fintype_card (α := δ)]
  gcongr

def aux_decl_644 (g M A : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) * ((A + 1) ^ A * (4 * M ^ 2) ^ A) +
  M ^ (2 * g) + (g + 1) ^ 2 + 4 * (A + (g + 1) ^ 2) + (2 * g + 2) + M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  12 ^ (4 * (g + 1).factorial * g) + A ^ 4 + A

theorem aux_le_lem_6278 {G G' : ℕ → ℕ} (hG : Lift G G') (g M A : ℕ) : aux_decl_644 g M A ≤ G' (g + M + A) := by
  have h := hG.1
  have lv : ∀ {x : ℕ}, x ≤ g + M + A → x ≤ G^[2] (g + M + A) := fun hx => hx.trans (h.aux_sym_582 _ _)
  have aux_sym_6544 : ∀ {x : ℕ}, x ≤ 1000 → x ≤ G^[2] (g + M + A) := fun hx => hx.trans (h.aux_le_lem_4309 _)
  have g2 := lv (x := g) (by omega)
  have M2 := lv (x := M) (by omega)
  have A2 := lv (x := A) (by omega)
  have aux_sym_7970 := aux_sym_6544 (x := 1) (by norm_num)
  have h_step_20885 := aux_sym_6544 (x := 2) (by norm_num)
  have h_step_15661 := aux_sym_6544 (x := 4) (by norm_num)
  have h_step_732 := aux_sym_6544 (x := 12) (by norm_num)
  have tg : 2 * g ≤ G^[3] (g + M + A) := h.aux_sym_351 h_step_20885 g2
  have g1 : g + 1 ≤ G^[3] (g + M + A) := h.aux_sym_266 g2 aux_sym_7970
  have aux_sym_7035 : M ^ 2 ≤ G^[3] (g + M + A) := h.aux_sym_32 M2 h_step_20885
  have A1 : A + 1 ≤ G^[3] (g + M + A) := h.aux_sym_266 A2 aux_sym_7970
  have aux_sym_705 : A ^ 4 ≤ G^[3] (g + M + A) := h.aux_sym_32 A2 h_step_15661
  have aux_sym_7326 : M ^ (2 * g) ≤ G^[4] (g + M + A) := h.aux_sym_32 (h.up M2 (by norm_num)) tg
  have aux_sym_6060 : 4 * M ^ 2 ≤ G^[4] (g + M + A) := h.aux_sym_351 (h.up h_step_15661 (by norm_num)) aux_sym_7035
  have aux_sym_7356 : (g + 1) ^ 2 ≤ G^[4] (g + M + A) := h.aux_sym_32 g1 (h.up h_step_20885 (by norm_num))
  have h_step_33435 : 2 * g + 2 ≤ G^[4] (g + M + A) := h.aux_sym_266 tg (h.up h_step_20885 (by norm_num))
  have aux_sym_4045 : (g + 1).factorial ≤ G^[4] (g + M + A) := h.aux_le_lem_55 g1
  have aux_sym_7019 : (A + 1) ^ A ≤ G^[4] (g + M + A) := h.aux_sym_32 A1 (h.up A2 (by norm_num))
  have aux_sym_10643 : (4 * M ^ 2) ^ A ≤ G^[5] (g + M + A) := h.aux_sym_32 aux_sym_6060 (h.up A2 (by norm_num))
  have aux_sym_10006 : M ^ (2 * g) * (4 * M ^ 2) ≤ G^[5] (g + M + A) := h.aux_sym_351 aux_sym_7326 aux_sym_6060
  have aux_sym_5722 : (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) ≤ G^[6] (g + M + A) := h.aux_sym_32 aux_sym_10006 (h.up aux_sym_7326 (by norm_num))
  have aux_sym_2976 : (A + 1) ^ A * (4 * M ^ 2) ^ A ≤ G^[6] (g + M + A) := h.aux_sym_351 (h.up aux_sym_7019 (by norm_num)) aux_sym_10643
  have T1 := h.aux_sym_351 aux_sym_5722 aux_sym_2976
  have aux_sym_9214 : A + (g + 1) ^ 2 ≤ G^[5] (g + M + A) := h.aux_sym_266 (h.up A2 (by norm_num)) aux_sym_7356
  have aux_sym_3388 : 4 * (A + (g + 1) ^ 2) ≤ G^[6] (g + M + A) := h.aux_sym_351 (h.up h_step_15661 (by norm_num)) aux_sym_9214
  have aux_sym_5046 : M ^ 2 * (2 * g + 2) ≤ G^[5] (g + M + A) := h.aux_sym_351 (h.up aux_sym_7035 (by norm_num)) h_step_33435
  have aux_sym_5926 : 4 * (g + 1).factorial ≤ G^[5] (g + M + A) := h.aux_sym_351 (h.up h_step_15661 (by norm_num)) aux_sym_4045
  have aux_sym_9099 : M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) ≤ G^[6] (g + M + A) := h.aux_sym_351 aux_sym_5046 aux_sym_5926
  have fg : 4 * (g + 1).factorial * g ≤ G^[6] (g + M + A) := h.aux_sym_351 aux_sym_5926 (h.up g2 (by norm_num))
  have aux_sym_5021 : 12 ^ (4 * (g + 1).factorial * g) ≤ G^[7] (g + M + A) := h.aux_sym_32 (h.up h_step_732 (by norm_num)) fg
  have s2 := h.aux_sym_266 T1 (h.up aux_sym_7326 (by norm_num))
  have aux_sym_7098 := h.aux_sym_266 s2 (h.up aux_sym_7356 (by norm_num))
  have aux_sym_9858 := h.aux_sym_266 aux_sym_7098 (h.up aux_sym_3388 (by norm_num))
  have aux_sym_4813 := h.aux_sym_266 aux_sym_9858 (h.up h_step_33435 (by norm_num))
  have aux_sym_2697 := h.aux_sym_266 aux_sym_4813 (h.up aux_sym_9099 (by norm_num))
  have aux_sym_6329 := h.aux_sym_266 aux_sym_2697 (h.up aux_sym_5021 (by norm_num))
  have h_step_12797 := h.aux_sym_266 aux_sym_6329 (h.up aux_sym_705 (by norm_num))
  have h_step_5113 := h.aux_sym_266 h_step_12797 (h.up A2 (by norm_num))
  exact hG.le h_step_5113 (by norm_num)

end AuxNs3253

open AuxNs3253 in
theorem aux_lem_21742 : AuxNs3253 := by
  intro G G' hG g M k n A δ _ Φ hL _ _ hΦ hs
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hL).ne'
  have hD := aux_le_lem_6278 hG g M A
  generalize G' (g + M + A) = D at hD ⊢
  unfold aux_decl_644 at hD
  generalize hT : 12 ^ (4 * (g + 1).factorial * g) = T at hD
  obtain ⟨fin, card⟩ := aux_sym_3852 (g := g) (M := M) (δ := δ) hM (AuxNs446.AuxNs90 Φ k)
  let := Fintype.ofFinite {t : AuxNs446 g M δ // t.AuxNs90 Φ k}
  have aux_sym_7579 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs143 Ω → AuxNs734 (2 / (4 * (g + 1).factorial : ℕ)) Ω :=
    (matrix_complex_lem_24 g).fld_801
  have one : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (by have := Nat.one_le_pow 2 (g + 1) (Nat.succ_pos g); omega)
  have h_step_22033 : ((12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ D := Nat.cast_le.2 (by rw [hT]; omega)
  have aux_sym_5157 : (A : ℝ) ^ 4 ≤ D := by exact_mod_cast (show A ^ 4 ≤ D by omega)
  have unit : ∀ B, AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} B fun ξ => auxDef_10911 (0 : Sym2 (Fin g) →₀ ℕ) ξ * 1 :=
    fun B => ((AuxNs5558.const IsOfFinOrder.one).congr fun ξ _ => by simp [auxDef_10911]).mono B.zero_le
  have aux_sym_3856 : ∀ (t : AuxNs446 g M δ) {ξ : Sym2 (Fin g) → ℂ},
      AuxNs734 (1 / (4 * (g + 1).factorial : ℕ)) (aux_decl_145 M ξ) → ∀ j, ‖t.aux_sym_42 Φ n (aux_decl_145 M ξ) j‖ ≤ D :=
    fun t ξ h j => (complex_norm_eq_of_matrix_lem_2 hM t n _ j).trans_le ((pow_le_pow_left₀ (norm_nonneg _)
      (hs.norm_le _ (h.aux_sym_178 (by positivity)) h _) 4).trans aux_sym_5157)
  let X : AuxNs886 (Sym2 (Fin g)) (aux_sym_10374 g M) Unit δ {t : AuxNs446 g M δ // t.AuxNs90 Φ k}
      (4 * k) 0 :=
    { domain := {ξ | aux_sym_4990 (aux_decl_145 M ξ)}
      reduced := {ξ | AuxNs143 (aux_decl_145 M ξ)}
      base := fun t ξ => t.1.sub.null (aux_decl_145 M ξ)
      fibre := fun _ _ => 1
      form := fun t ξ => t.1.aux_sym_42 Φ n (aux_decl_145 M ξ)
      denominator := 0
      size := fun ξ => matrixComplexSumDef_3 (aux_decl_145 M ξ)
      isOpen := complex_lem_76
      isPreconnected := complex_lem_195
      fld_1919 := fun ξ hξ => AuxNs143.aux_sym_5808 hξ
      aux_sym_3319 := fun ξ hξ t ht => of_complex_lem_55 hξ ht
      fld_326 := fun t b => ⟨_, aux_sym_9383 hM t.1.sub b⟩
      fld_516 := fun _ _ => ⟨0, unit 0⟩
      aux_sym_4736 := fun t j => ⟨_, (aux_lem_1776 hM hs t.1 j).congr fun _ _ => (one_mul _).symm⟩
      conjugate := fun t t' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := t.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := t'.2.1 Ω h₁
        obtain ⟨aux_sym_444, rfl⟩ := eq_of_matrix_complex_lem_190 hM k₁.1
        obtain ⟨c, hc, e₁, e₂⟩ := aux_lem_17 h₃ k₃ n
        exact ⟨aux_sym_444, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      reduce := fun t ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := t.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := aux_lem_15611 h₁
        obtain ⟨u, k₃, k₄⟩ := exists_of_matrix_complex_lem_5 hΦ h₁ k₂
        obtain ⟨aux_sym_444, rfl⟩ := eq_of_matrix_complex_lem_190 hM k₁.symm
        obtain ⟨c, hc, e₁, e₂⟩ := aux_lem_17 h₃ k₄ n
        exact ⟨⟨u, k₃⟩, aux_sym_444, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      upper := ⟨M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial), D,
        {ξ | AuxNs734 (1 / (4 * (g + 1).factorial : ℕ)) (aux_decl_145 M ξ)},
        fun ξ hξ x => le_trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (im _ hξ x),
        fun ξ hξ => AuxNs734.aux_sym_178 (by positivity) hξ, fun ξ hξ B hB t ht => (im _ hξ).shift aux_sym_7579 hB ht,
        fun t ξ hξ => ⟨fun a => (norm_le_of_complex_lem_45 hM t.1.sub hξ a).trans h_step_22033, fun _ => norm_one.trans_le one,
          aux_sym_3856 t.1 hξ⟩⟩
      lower := fun t ξ hξ => by
        obtain ⟨b, hb⟩ := AuxNs143.norm_le_lem_257 hξ hL
        obtain ⟨a, rfl⟩ := t.1.sub.surjective b
        exact ⟨⟨a, hb.trans_eq (norm_eq_lem_132 hM _ (AuxNs143.aux_sym_5808 hξ) a).symm⟩, (), by norm_num⟩
      compact := fun r => ⟨_, complex_compact_mem_of_matrix_lem hM (compact_le_lem_4 g r), fun ξ hξ => hξ.1.aux_sym_5808,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      complex_fld_3 := fun t ξ hξ u _ v hd _ => by
        refine aux_eq_zero_lem_1204 hM (AuxNs143.eq_zero_of_complex_deriv_lem_16 hξ hL (of_complex_lem_542 v) (c := u)
          fun b => ?_)
        obtain ⟨a, rfl⟩ := t.1.sub.surjective b
        have p := norm_eq_lem_24 hM t.1.sub a (t.1.sub.map a)
        have p0 : t.1.sub.phase a * complexDef_561 (t.1.sub.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (t.1.sub.phase a * complexDef_561 (t.1.sub.map a))⁻¹
        simp only [AuxNs312.null, aux_eq_lem_6215 (of_complex_lem_542 _), ← mul_assoc (t.1.sub.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [eq_of_complex_lem_1064] using k }
  have c₂ : Fintype.card (aux_sym_6119 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have cS : Nat.card {t : AuxNs446 g M δ // t.AuxNs90 Φ k} ≤
      (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) * ((A + 1) ^ A * (4 * M ^ 2) ^ A) := by
    refine card.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_))
    · exact (Nat.pow_le_pow_left (by have := hs.card_le; omega) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) hs.card_le)
    · exact Nat.pow_le_pow_right (by positivity) hs.card_le
  have sized : X.AuxNs302 D :=
    { card := ⟨(aux_sym_5335 g).trans (by omega), by
        rw [show Fintype.card (aux_sym_10374 g M) = _ from c₂]; omega, by simp; omega,
        by have := hs.card_le; omega, by rw [← Nat.card_eq_fintype_card]; omega⟩
      degree := by simp [X]
      base := fun t a => (aux_sym_9383 hM t.1.sub a).mono (by omega)
      fibre := fun _ _ => unit _
      form := fun t j => ((aux_lem_1776 hM hs t.1 j).mono (by have := aux_sym_5335 g; omega)).congr
        fun _ _ => (one_mul _).symm
      upper := fun ξ hξ B hB t ht => by
        have k := (im _ hξ).shift aux_sym_7579 (le_trans (by omega) hB) ht
        exact ⟨AuxNs734.aux_sym_178 (by positivity) k, fun s => ⟨fun a => (norm_le_of_complex_lem_45 hM s.1.sub k a).trans h_step_22033,
          fun _ => norm_one.trans_le one, aux_sym_3856 s.1 k⟩⟩ }
  refine ⟨_, _, X, sized, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    fun r hr => ?_, fun _ _ => rfl, rfl, ⟨AuxNs446.aux_sym_169, AuxNs446.aux_lem_2716⟩, fun Ω h_step_54887 => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.sub.aux_sym_6206 χ hχ (aux_decl_185 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_eq_lem_132 hM _ (AuxNs143.aux_sym_5808 hξ) _).trans_le (AuxNs143.norm_exp_le_lem_12 hξ ha)⟩
  · obtain ⟨c, c0, hc⟩ := hr
    refine ⟨c ^ 4, by positivity, fun t ξ hξ => ?_⟩
    obtain ⟨j, hj⟩ := hc _ hξ
    refine ⟨t.1.perm.symm j, ?_⟩
    change _ * Real.exp (-(_ * matrixComplexSumDef_3 (aux_decl_145 M ξ))) ≤ ‖t.1.aux_sym_42 Φ n (aux_decl_145 M ξ) (t.1.perm.symm j)‖
    rw [complex_norm_eq_of_matrix_lem_2 hM, Equiv.apply_symm_apply, norm_mul, Complex.norm_natCast]
    have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hs.pos
    calc c ^ 4 * Real.exp (-(4 * r * matrixComplexSumDef_3 (aux_decl_145 M ξ)))
        = (c * Real.exp (-(r * matrixComplexSumDef_3 (aux_decl_145 M ξ)))) ^ 4 := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
      _ ≤ ‖Φ (aux_decl_145 M ξ) j‖ ^ 4 := pow_le_pow_left₀ (by positivity) hj 4
      _ ≤ (n * ‖Φ (aux_decl_145 M ξ) j‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) n1) 4
  · obtain ⟨ξ, rfl⟩ := eq_of_matrix_complex_lem_190 hM h_step_54887.1
    exact ⟨ξ, h_step_54887, AuxNs446.eq_of_matrix_complex_lem_71 _, funext fun j => by simp [X, AuxNs446.aux_sym_42, AuxNs446.aux_sym_169]⟩

end aux_sym_5167.aux_sym_6953.AuxNs6656
