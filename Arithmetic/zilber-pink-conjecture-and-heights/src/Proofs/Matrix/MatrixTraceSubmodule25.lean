import Proofs.Matrix.MatrixSubmoduleLinearMap89
import Proofs.Matrix.MatrixTraceSubmodule14
import Proofs.Matrix.MatrixDetEuclideanLe
import Proofs.Matrix.MatrixComplexFinsetEq6
import Proofs.Matrix.MatrixTraceSubmoduleEq10
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6390
open Matrix Complex aux_sym_9078 Filter Topology Kronecker
open aux_sym_3620 (E aux_sym_6058 Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def aux_sym_360 (j R : ℕ) (f : ℕ → ℕ) : Prop := ∃ e : ℕ, Le j R e ∧ ∀ N, f N ≤ (N + 2) ^ e
section
variable {i j R : ℕ} {f h : ℕ → ℕ}
theorem aux_sym_360.mono (x : aux_sym_360 i R f) (y : i ≤ j := by decide) : aux_sym_360 j R f := x.imp fun _ x => ⟨x.1.mono y, x.2⟩
theorem aux_sym_360.const (R c : ℕ) (x : Le 2 R c := by first | exact aux_sym_3620.Le.aux_decl_256 (by assumption) | (apply aux_sym_3620.Le.aux_lem_283; decide)) :
    aux_sym_360 2 R fun _ => c := ⟨c, x, fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)⟩
theorem aux_sym_360.aux_decl_6 (R : ℕ) : aux_sym_360 0 R fun N => N := ⟨1, Le.aux_sym_373, fun N => by simp⟩
theorem aux_sym_360.mul : aux_sym_360 i R f → aux_sym_360 j R h → aux_sym_360 (max i j + 1) R fun N => f N * h N := fun ⟨a, x, ha⟩ ⟨b, y, hb⟩ =>
  ⟨a + b, (x.mono (le_max_left _ _)).add (y.mono (le_max_right _ _)),
    fun N => pow_add (N + 2) a b ▸ Nat.mul_le_mul (ha N) (hb N)⟩
theorem aux_sym_360.add : aux_sym_360 i R f → aux_sym_360 j R h → aux_sym_360 (max i j + 1 + 1) R fun N => f N + h N := fun ⟨a, x, ha⟩ ⟨b, y, hb⟩ =>
  ⟨a + b + 1, ((x.mono (le_max_left _ _)).add (y.mono (le_max_right _ _))).add Le.aux_sym_373, fun N => by
    have h1 := (ha N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [pow_succ]
    nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]⟩
theorem aux_sym_360.pow' {k : ℕ} : aux_sym_360 i R f → Le j R k → aux_sym_360 (max i j + 1) R fun N => f N ^ k := fun ⟨a, x, ha⟩ y =>
  ⟨a * k, (x.mono (le_max_left _ _)).mul (y.mono (le_max_right _ _)),
    fun N => pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (ha N) k⟩
theorem aux_sym_360.pow (k : ℕ) (x : aux_sym_360 i R f) (y : k ≤ 65536 := by decide) : aux_sym_360 (max i 0 + 1) R fun N => f N ^ k :=
  x.pow' (Le.aux_lem_283 y)
theorem aux_sym_360.comp : aux_sym_360 i R f → aux_sym_360 j R h → aux_sym_360 (max (max j 2 + 1 + 1) i + 1) R fun N => f (h N) := fun ⟨_, x, ha⟩ hh =>
  ((hh.add (aux_sym_360.const R 2)).pow' x).imp fun _ hb => ⟨hb.1, fun N => (ha _).trans (hb.2 N)⟩
theorem aux_sym_360.val {N : ℕ} (x : aux_sym_360 i R f) (y : Le i R N) : Le (i + 1 + 2) R (f N) :=
  let ⟨_, a, b⟩ := x; ((y.add Le.aux_sym_373).pow (a.mono (Nat.le_succ i))).aux_sym_224 (b N)
end
theorem of_card_lem_77 (R : ℕ) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ R := by assumption) : aux_sym_360 6 R (aux_sym_2926 κ) :=
  ((aux_sym_360.const R _ (Le.aux_lem_357 (j := 0) (Le.aux_decl_256 h))).mul
    (((aux_sym_360.aux_decl_6 R).add (aux_sym_360.const R 1)).pow' (Le.aux_decl_256 (j := 0) h))).mono
theorem of_card_lem_71 (R : ℕ) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ R := by assumption) : aux_sym_360 7 R (aux_sym_1352 κ) :=
  ((of_card_lem_77 R κ).comp ((aux_sym_360.const R (Fintype.card κ)).mul ((aux_sym_360.aux_decl_6 R).mul (aux_sym_360.aux_decl_6 R)))).mono
def AuxStruct245 (g r R : ℕ) : Prop := Fintype.card (aux_sym_6975 g) ≤ R ∧ Fintype.card (aux_sym_6975 g × aux_sym_6975 g) ≤ R ∧ Fintype.card (aux_sym_6975 g × Fin r) ≤ R ∧
  Fintype.card (Fin r × Fin r) ≤ R ∧ Fintype.card (aux_sym_6975 (g + r)) ≤ R ∧ Fintype.card (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) ≤ R
theorem aux_lem_5208 {R₀ R : ℕ} (hB : aux_sym_6058 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀) (h : E 1 R₀ ≤ R) : AuxStruct245 g r R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine le_trans (aux_sym_3620.aux_sym_10407 hB ?_) h <;>
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;>
    repeat' first | exact Le.aux_decl_256 hg | exact Le.aux_decl_256 hr | apply Le.mul | apply Le.add

theorem matrix_submodule_lem_2 {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    AuxNs4273 (⊤ : Submodule ℚ (Matrix m n ℚ)) 1 := fun A _ => by
  rw [matrix_eq_sum_single A]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (A i j) = A i j • single i j (1 : ℚ) by simp]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, aux_lem_32845 i j⟩)
theorem card_lem_108 (m1 : auxDef_11792) {p q s} (hp : p = ⊥ ∨ p = ⊤) (hq : AuxNs4273 q 1) (hs : AuxNs4273 s 1) :
    AuxNs4273 (aux_sym_852 (g := g) (r := r) m1 p q s) (1 + Fintype.card (aux_sym_6975 g) * (1 * 1)) := by
  rintro _ ⟨⟨c, a, v, S⟩, ⟨h1, h2, h3, -⟩, rfl⟩
  have ib : ∀ a v S, aux_sym_4484 1 a → aux_sym_4484 1 v → aux_sym_4484 1 S → aux_sym_4484 (1 + Fintype.card (aux_sym_6975 g) * (1 * 1)) (linearMapDef_123 ℚ m1 ((0 : ℚ), a, v, S) : AuxNs196 (g + r) ℚ) :=
    fun a v S x y z => by have := card_lem_102 (k := 0) zero_le_one x y z; rwa [Nat.cast_zero] at this
  rw [show (c, a, v, S) = c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S) by simp, map_add, map_add, map_add,
    map_smul]
  let Z : Set (AuxNs196 (g + r) ℚ) := {A ∈ aux_sym_852 m1 p q s | aux_sym_4484 (1 + Fintype.card (aux_sym_6975 g) * (1 * 1)) A}
  refine add_mem (add_mem (add_mem ?_
    (push (s := Z) hq (linearMapDef_123 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) (fun B b m => ⟨⟨(0, _, 0, 0),
      ⟨zero_mem _, m, zero_mem _, trivial⟩, rfl⟩, ib _ 0 0 ⟨B, b, rfl⟩ matrix_lem_54 matrix_lem_54⟩) a h2))
    (push (s := Z) hs (linearMapDef_123 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) (fun B b m => ⟨⟨(0, 0, _, 0),
      ⟨zero_mem _, zero_mem _, m, trivial⟩, rfl⟩, ib 0 _ 0 matrix_lem_54 ⟨B, b, rfl⟩ matrix_lem_54⟩) v h3))
    (push (s := Z) matrix_submodule_lem_2 (linearMapDef_123 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _) (fun B b _ =>
      ⟨⟨(0, 0, 0, _), ⟨zero_mem _, zero_mem _, zero_mem _, trivial⟩, rfl⟩, ib 0 0 _ matrix_lem_54 matrix_lem_54 ⟨B, b, rfl⟩⟩) S trivial)
  rcases hp with rfl | rfl
  · rw [show c = 0 from h1, zero_smul]; exact zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, ⟨trivial, zero_mem _, zero_mem _, trivial⟩, rfl⟩, ?_⟩)
    have := card_lem_102 (g := g) (r := r) (k := 1) le_rfl matrix_lem_54 matrix_lem_54 matrix_lem_54
    rwa [Nat.cast_one] at this
theorem aux_eq_lem_2374 (c : ℚ) (a v S) (j : Fin r) : aux_sym_241 c a v S *ᵥ low ℚ g j = (-c) • low ℚ g j := by
  ext i
  obtain ⟨x | x | x, rfl⟩ := (aux_sym_7858 g r).surjective i <;>
    simp [show low ℚ g j = Pi.single (aux_sym_7858 g r (.inr (.inl j))) 1 from rfl, aux_sym_241, aux_sym_7739, one_apply, Pi.single_apply]
  split_ifs <;> simp
theorem aux_exists_lem_101 (m1 : auxDef_11792) (R : ℕ) (hd : AuxStruct245 g r R) {p q s} (hp : p = ⊥ ∨ p = ⊤) (hq : AuxNs4273 q 1) (hs : AuxNs4273 s 1) :
    ∃ f, aux_sym_360 14 R f ∧ ∀ U N, AuxNs2290 U N → AuxNs4273 (U ⊓ aux_sym_852 (g := g) (r := r) m1 p q s) (f N) := by
  obtain ⟨d1, -, -, -, -, aux_sym_7310⟩ := hd
  exact ⟨_, ((of_card_lem_71 R _ aux_sym_7310).comp ((aux_sym_360.aux_decl_6 R).add ((of_card_lem_71 R _ aux_sym_7310).comp ((aux_sym_360.const R 1).add
    ((aux_sym_360.const R (Fintype.card (aux_sym_6975 g))).mul (aux_sym_360.const R (1 * 1))))))).mono,
    fun _ _ hU => aux_lem_6833 (hU.aux_decl_208 (aux_lem_18467 (card_lem_108 m1 hp hq hs)))⟩
theorem exists_of_submodule_lem (m1 : auxDef_11792) (R : ℕ) (hd : AuxStruct245 g r R) {𝔭 : Submodule ℚ (AuxNs196 (g + r) ℚ)} (h : ∀ A, A ∈ 𝔭 ↔ auxDef_2505 A) :
    ∃ f, aux_sym_360 17 R f ∧ ∀ U N, AuxNs2290 U N → AuxNs4273 (U ⊓ 𝔭) (f N) := by
  obtain ⟨f, pf, hf⟩ := aux_exists_lem_101 m1 R hd (.inr rfl) matrix_submodule_lem_2 matrix_submodule_lem_2
  have aux_sym_6133 := hd.2.2.2.2.1
  let Φ : AuxNs196 (g + r) ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ := LinearMap.mulRight ℚ (J (Fin (g + r)) ℚ) ∘ₗ
    (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin (g + r)) ℚ)
  have e : AuxNs2290 (LinearMap.ker Φ) (Fintype.card (aux_sym_6975 (g + r)) * (1 * 1) + Fintype.card (aux_sym_6975 (g + r)) * (1 * 1)) :=
    ⟨Set.range fun p : aux_sym_6975 (g + r) × aux_sym_6975 (g + r) => entryLinearMap ℚ ℚ p.1 p.2 ∘ₗ Φ, by
      rintro _ ⟨p, rfl⟩
      exact iff_of_matrix_lem_27.2 fun a b => iff_of_matrix_lem_27.1 (((aux_lem_32845 a b).aux_sym_79.mul aux_lem_29001).add (aux_lem_29001.mul (aux_lem_32845 a b))) p.1 p.2,
    fun x => ⟨by rintro hx _ ⟨p, rfl⟩; exact congrFun (congrFun hx p.1) p.2,
      fun hx => Matrix.ext fun a b => hx _ ⟨(a, b), rfl⟩⟩⟩
  have n := (aux_sym_360.const R (Fintype.card (aux_sym_6975 (g + r)))).mul (aux_sym_360.const R (1 * 1))
  refine ⟨_, (pf.comp ((aux_sym_360.aux_decl_6 R).add (n.add n))).mono, fun U N hU => ?_⟩
  have : 𝔭 = LinearMap.ker Φ ⊓ aux_sym_852 m1 ⊤ ⊤ ⊤ := Submodule.ext fun A => (h A).trans ⟨fun x => ⟨x.1, by
      obtain ⟨c, a, v, S, -, -, e⟩ := (aux_iff_lem_698 m1).1 x
      exact (aux_iff_lem_1656 m1).2 ⟨c, trivial, a, trivial, v, trivial, S, e.symm⟩⟩, fun x => ⟨x.1, by
      obtain ⟨c, -, a, -, v, -, S, rfl⟩ := (aux_iff_lem_1656 m1).1 x.2
      exact ⟨-c, aux_eq_lem_2374 c a v S⟩⟩⟩
  rw [this, ← inf_assoc]
  exact hf _ _ (hU.aux_decl_208 e)

theorem matrix_exists_of_card_lem (n : Type) [Fintype n] [DecidableEq n] (R : ℕ) (d1 : Fintype.card n ≤ R)
    (d2 : Fintype.card (n × n) ≤ R) : ∃ f, aux_sym_360 9 R f ∧ ∀ (𝔪 : LieSubalgebra ℚ (Matrix n n ℚ)) N,
    AuxNs4273 𝔪.toSubmodule N → AuxNs2290 𝔪.normalizer.toSubmodule (f N) := by
  refine ⟨_, aux_sym_360.mono ((aux_sym_360.const R (Fintype.card (n × n))).mul ((of_card_lem_71 R (n × n)).mul
    (((aux_sym_360.const R (Fintype.card n)).mul ((aux_sym_360.const R 1).mul (aux_sym_360.aux_decl_6 R))).add
      ((aux_sym_360.const R (Fintype.card n)).mul ((aux_sym_360.aux_decl_6 R).mul (aux_sym_360.const R 1)))))), fun 𝔪 N h => ?_⟩
  obtain ⟨Λ, h1, h2⟩ := aux_lem_18467 h
  refine ⟨{l' | ∃ l ∈ Λ, ∃ y ∈ 𝔪, aux_sym_4484 N y ∧ l' = l ∘ₗ (LinearMap.mulRight ℚ y - LinearMap.mulLeft ℚ y)}, ?_, fun x => ?_⟩
  · rintro _ ⟨l, hl, y, -, hy, rfl⟩
    exact iff_of_matrix_lem_27.2 fun i j => (h1 l hl).val (((aux_lem_32845 i j).mul hy).aux_sym_60 (hy.mul (aux_lem_32845 i j)))
  · refine (𝔪.mem_normalizer_iff x).trans ⟨?_, fun hx y hy => ?_⟩
    · rintro hx _ ⟨l, hl, y, hy, -, rfl⟩
      exact (h2 _).1 (hx y hy) l hl
    · exact Submodule.span_le (p := 𝔪.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x)) |>.2
        (fun z hz => (h2 _).2 fun l hl => hx _ ⟨l, hl, z, hz.1, hz.2, rfl⟩) (h hy)
theorem aux_lem_8084 (s1 : AuxNs238) (aux_sym_7098 : aux_sym_9301) (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {c : ℝ}
    (hc : 0 < c) (R₀ R : ℕ) (hB : aux_sym_6058 R₀) (d0 : Fintype.card (m × n) ≤ R₀) (d1 : (c ^ 2)⁻¹ ≤ R₀) (hR : aux_sym_3620.E 5 R₀ ≤ R) :
    ∃ f, aux_sym_360 11 R f ∧ ∀ (Q : Matrix m m ℝ) χ (Q' : Matrix n n ℝ) χ' (E : Matrix m m ℤ) (E' : Matrix n n ℤ)
      (U : Submodule ℚ (Matrix m n ℚ)) (𝒢 : Set (Matrix m n ℤ)) (X : ℕ), aux_sym_7418 c Q χ → aux_sym_7418 c Q' χ' →
      (∀ x ∈ 𝒢, aux_sym_10749 ℚ x ∈ U) → U ≤ Submodule.span ℚ (aux_sym_10749 ℚ '' 𝒢) → (∀ x ∈ 𝒢, ∀ y ∈ 𝒢, |((E * x * E')ᵀ * y).trace| ≤ X) →
      (∀ x ∈ U, ∃ z ∈ aux_sym_9204 ℝ U, Q * aux_sym_4062 x * Q' = aux_sym_10749 ℝ E * z * aux_sym_10749 ℝ E') → AuxNs4273 U (f X) := by
  obtain ⟨C, d2, hC⟩ := aux_lem_13601 (m × n) (c ^ 2) (by positivity) R₀ hB d0 d1
  have d3 : ⌈C⌉₊ ≤ R := (Nat.ceil_le.2 d2).trans hR
  have aux_sym_5663 : Fintype.card (m × n) ≤ R := (aux_sym_3620.aux_sym_8093 5 d0).trans hR
  obtain ⟨c', -, hc'⟩ := s1 (m × n) (c ^ 2) (by positivity)
  refine ⟨_, aux_sym_360.mono ((aux_sym_360.const R ⌈C⌉₊).mul ((((of_card_lem_77 R (m × n)).pow 2).mul (aux_sym_360.const R (Fintype.card (m × n)))).add (aux_sym_360.const R 1))),
    fun Q χ Q' χ' E E' U 𝒢 X w w' g1 g2 aux_sym_8244 aux_sym_10718 => ?_⟩
  have hw := ((aux_sym_7098 m n c Q χ hc w).2 Q' χ' w').1
  have hp := (hc' _ _ hw).1
  have hu := hp.det_pos.ne'.isUnit
  obtain ⟨H, D, h1, h2, h3, h4, h5, -, h7⟩ := proj (fun x : 𝒢 => matrixLinearMapDef_14 ℤ x.1) _ (E ⊗ₖ E'ᵀ) X hp (fun x => by
      obtain ⟨z, hz, e⟩ := aux_sym_10718 _ (g1 x.1 x.2)
      refine ⟨matrixLinearMapDef_14 ℝ z, of_matrix_lem_314 ℝ g2 ((Submodule.span ℝ _).comap (matrixLinearMapDef_14 ℝ).toLinearMap) ?_ hz, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        rw [eq_of_matrix_lem_758]
        exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      · rw [aux_sym_4062, eq_of_matrix_lem_758] at e
        rw [← w'.1.eq, show matrixDef_73 (E ⊗ₖ E'ᵀ) = aux_sym_10749 ℝ E ⊗ₖ (aux_sym_10749 ℝ E')ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _,
          eq_of_matrix_lem_117, ← e]
        exact eq_of_matrix_lem_117 Q Q' (aux_sym_10749 ℝ x.1))
    fun x y => by rw [eq_of_matrix_lem_117, aux_eq_lem_5330]; exact aux_sym_8244 _ x.2 _ y.2
  have h_step_21241 := hC _ _ ((aux_sym_2926 (m × n) X ^ 2 * Fintype.card (m × n) + 1 : ℕ) : ℝ) {H} hw (by positivity) (by
      rintro _ rfl
      rw [h5, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, matrixDef_73, ← eq_of_matrix_lem_329]
      refine (AddMonoidHom.map_trace (Int.castAddHom ℝ) _).symm.trans_le ?_
      have := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2)
        (Nat.cast_nonneg (α := ℤ) (Fintype.card (m × n)))
      rw [Int.coe_castAddHom]
      beta_reduce
      exact_mod_cast (h7.trans this).trans (le_add_of_nonneg_right zero_le_one)) H rfl (by
      rw [Matrix.mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ hu]
      exact Submodule.subset_span ⟨H, rfl, rfl⟩)
  refine g2.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  have h_step_256 : (D : ℚ) • aux_sym_10749 ℚ x = ∑ k, (x k.1 k.2 : ℚ) • aux_sym_10749 ℚ ((matrixLinearMapDef_14 ℤ).symm (Hᵀ k)) := by
    ext i j
    have : ∑ k, H (i, j) k * x k.1 k.2 = D * x i j := congrFun (h3 ⟨x, hx⟩) (i, j)
    rw [Matrix.sum_apply]
    show (D : ℚ) * (x i j : ℤ) = ∑ k, (x k.1 k.2 : ℚ) * (H (i, j) k : ℤ)
    simp only [mul_comm (H _ _)] at this
    exact_mod_cast this.symm
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h_step_256]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨mem_of_matrix_submodule_lem_20 (fun y : 𝒢 => g1 y.1 y.2) (h4 k), _, fun i j => ?_, rfl⟩)
  have := (h_step_21241 (i, j) k).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
  show |H (i, j) k| ≤ _
  exact_mod_cast this
theorem aux_mem_lem_1025 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_10256 : aux_sym_3740) (s1 : AuxNs238) (aux_sym_7098 : aux_sym_9301) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_6905 : finrankComplexDef_5)
    (g r : ℕ) {c : ℝ} (hc : 0 < c)
    (R₀ : ℕ) (hB : aux_sym_6058 R₀) (hg : g ≤ R₀) (hr₀ : r ≤ R₀) (hc' : c⁻¹ ≤ R₀) (R : ℕ) (hR : E 9 R₀ ≤ R) : ∃ f, aux_sym_360 29 R f ∧ ∀ (𝔨 𝔪 : Lie (g + r)) T (γ : aux_sym_5458 g) b s N, s.IsSymm →
      aux_sym_8668 (aux_sym_175 (aux_sym_345 γ.1) b s) 𝔨 𝔪 → AuxNs4273 𝔪.toSubmodule N → aux_sym_5787 𝔨 T → AuxNs143 c (aux_sym_358 T) → aux_sym_237 g r ∈ 𝔨.normalizer →
      AuxNs4273 (aux_decl_421 𝔨).toSubmodule (f N) ∧ AuxNs4273 (aux_decl_233 𝔨) (f N) ∧ AuxNs4273 (aux_decl_287 𝔨) (f N) := by
  have hd : AuxStruct245 g r R := aux_lem_5208 hB hg hr₀ ((aux_sym_3620.aux_le_lem_9176 (by decide) _).trans hR)
  obtain ⟨d1, d2, d3, aux_sym_5663, aux_sym_6133, aux_sym_7310⟩ := id hd
  obtain ⟨u1, aux_sym_8753, aux_sym_10939, -⟩ : AuxStruct245 g r (E 2 R₀) := aux_lem_5208 hB hg hr₀ (aux_sym_3620.aux_le_lem_9176 (by decide) _)
  obtain ⟨c1, u4, hc1, h4⟩ := aux_lem_20946 g c hc R₀ hB hg hc'
  obtain ⟨c2, h_step_45198, aux_sym_514, h1⟩ := aux_lem_13454 (aux_sym_6975 g) c1 hc1 _ (hB.E 2) u1 u4
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_45198
  have hc3 : 0 < min (min c1 c2) 1 := by positivity
  have h_step_16111 : (min (min c1 c2) 1)⁻¹ ≤ E 3 R₀ := by
    rcases min_choice (min c1 c2) 1 with e | e <;> rw [e]
    · rcases min_choice c1 c2 with e | e <;> rw [e]
      exacts [aux_sym_3620.aux_le_lem_10282 u4, h_step_45198]
    · rw [_root_.inv_one]; exact_mod_cast le_trans (by decide) (hB.E 3)
  have h_step_49931 : (min (min c1 c2) 1 ^ 2)⁻¹ ≤ E 4 R₀ := by
    rw [← inv_pow]; exact aux_sym_3620.aux_decl_526 hB (aux_sym_3620.AuxNs1116.pow (aux_sym_3620.AuxNs1116.aux_decl_256 (by positivity) h_step_16111) Le.aux_sym_373)
  have h_step_19994 : E 5 (E 4 R₀) ≤ R := (aux_sym_3620.aux_eq_lem_9873 5 4 R₀).trans_le hR
  obtain ⟨aux_sym_6612, aux_sym_10645, hr0⟩ := aux_lem_8084 s1 aux_sym_7098 (aux_sym_6975 g) (aux_sym_6975 g) hc3 _ R (hB.E 4) (aux_sym_3620.up aux_sym_8753) h_step_49931 h_step_19994
  obtain ⟨r1, aux_sym_6641, hr1⟩ := aux_lem_8084 s1 aux_sym_7098 (aux_sym_6975 g) (Fin r) hc3 _ R (hB.E 4) (aux_sym_3620.up aux_sym_10939) h_step_49931 h_step_19994
  obtain ⟨aux_sym_1305, aux_sym_781, aux_sym_706⟩ := aux_exists_lem_101 m1 R hd (.inl rfl) matrix_submodule_lem_2 matrix_submodule_lem_2
  obtain ⟨f1, aux_sym_3516, hf1⟩ := aux_exists_lem_101 m1 R hd (q := ⊥) (.inl rfl) bot_le matrix_submodule_lem_2
  obtain ⟨f2, pf2, hf2⟩ := aux_exists_lem_101 m1 R hd (q := ⊥) (s := ⊥) (.inl rfl) bot_le bot_le
  have aux_sym_5270 := aux_sym_781.comp (of_card_lem_71 R (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)))
  have aux_sym_5336 := aux_sym_3516.comp (of_card_lem_71 R (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)))
  have n0 := aux_sym_360.const R (Fintype.card (aux_sym_6975 g))
  refine ⟨_, aux_sym_360.mono (((aux_sym_10645.comp ((aux_sym_360.const R (Fintype.card (aux_sym_6975 g × aux_sym_6975 g))).mul
      ((n0.mul ((n0.mul ((aux_sym_360.const R 1).mul aux_sym_5270)).mul (aux_sym_360.const R 1))).mul aux_sym_5270))).add
    (aux_sym_6641.comp ((aux_sym_360.const R (Fintype.card (aux_sym_6975 g × Fin r))).mul ((n0.mul ((aux_sym_360.const R 1).mul aux_sym_5336)).mul aux_sym_5336)))).add
    (pf2.comp (of_card_lem_71 R (aux_sym_6975 (g + r) × aux_sym_6975 (g + r))))), fun 𝔨 𝔪 T γ b s N hs aux_sym_4629 hm hN hr hw => ?_⟩
  have hγ := ((aux_sym_1247 g).2.1 γ).1
  have hu := SymplecticGroup.symplectic_det hγ
  have hp := hN.2.1
  obtain ⟨-, a2, a3, -⟩ := aux_sym_6905 g r T hN.1
  obtain ⟨t1, -, -, aux_sym_8421⟩ := a3 𝔨 hp hw
  obtain ⟨n1, aux_sym_6544, -⟩ := (a2 _ _ _ t1).2.1 (aux_sym_8421 hN).1
  have aux_sym_6643 := (h4 _ hr).1
  have aux_sym_3055 := (aux_sym_7098 _ Unit c1 _ _ hc1 aux_sym_6643).1 _ hc3 ((min_le_left _ _).trans (min_le_left _ _))
  have aux_sym_2416 := (aux_sym_7098 _ Unit c2 _ _ aux_sym_514 (h1 _ _ aux_sym_6643).2).1 _ hc3 ((min_le_left _ _).trans (min_le_right _ _))
  have aux_sym_9490 := (aux_sym_7098 (Fin r) Unit 1 1 (fun _ => 1) one_pos ⟨isSymm_one, fun _ => one_pos, fun i j => by
    rw [one_apply]; split_ifs <;> simp, fun m => by simp [dotProduct, sq]⟩).1 _ hc3 (min_le_right _ _)
  have e := aux_lem_18467 hm
  have aux_sym_7635 : γ.1 * γ⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have aux_sym_7167 := SymplecticGroup.mem_iff'.1 γ.2
  have aux_sym_4350 := SymplecticGroup.mem_iff.1 γ⁻¹.2
  have hz : aux_sym_10749 ℚ γ⁻¹.1 = (aux_sym_345 γ.1)⁻¹ := (aux_eq_lem_16242 γ).symm
  refine ⟨of_matrix_lem_315 (hr0 _ _ _ _ (J _ ℤ) (J _ ℤ) _ {z | aux_sym_10749 ℚ z ∈ aux_decl_421 𝔨 ∧ ∀ i j, |(γ.1 * z * γ⁻¹.1) i j| ≤ aux_sym_1305 (aux_sym_1352 (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) N)} _
      aux_sym_3055 aux_sym_2416 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    of_matrix_lem_315 (hr1 _ _ _ _ (J _ ℤ) 1 _ {z | aux_sym_10749 ℚ z ∈ aux_decl_233 𝔨 ∧ ∀ i j, |(γ.1 * z) i j| ≤ f1 (aux_sym_1352 (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) N)} _
      aux_sym_3055 aux_sym_9490 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), of_matrix_lem_315 (fun x hx => ?_) (Nat.le_add_left _ _)⟩
  · have h2 := (aux_sym_4629 _).1 ((aux_iff_lem_178 m1 hp).1 hx)
    rw [aux_lem_19807 aux_sym_1112 hγ b hs 0 (t1.1 x hx)] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (aux_sym_706 _ _ e) (mulRightLinearMap _ ℚ (aux_sym_345 γ.1) ∘ₗ
      mulLeftLinearMap _ ℚ (aux_sym_345 γ.1)⁻¹ ∘ₗ aux_sym_7430 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (aux_iff_lem_1656 m1).2 ⟨0, rfl, _, trivial, _, trivial, _, rfl⟩⟩)
    · show x = (aux_sym_345 γ.1)⁻¹ * aux_sym_7430 ℚ _ * aux_sym_345 γ.1
      rw [aux_eq_lem_10056, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    · obtain ⟨_, rfl, a, -, v, -, S, e1⟩ := (aux_iff_lem_1656 m1).1 hB'.2
      obtain ⟨v', S', aux_sym_8407, -⟩ := aux_decl_16 m1 aux_sym_1112 hγ b hs hp aux_sym_4629 (e1.symm ▸ hB'.1 :)
      have e2 : aux_sym_10749 ℚ (γ⁻¹.1 * aux_sym_7430 ℤ B * γ.1) = (aux_sym_345 γ.1)⁻¹ * aux_sym_7430 ℚ (aux_sym_10749 ℚ B) * aux_sym_345 γ.1 := by
        rw [eq_of_matrix_lem_329, eq_of_matrix_lem_329, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, aux_eq_lem_10056]
        exact (aux_iff_lem_178 m1 hp).2 (aux_sym_6678 m1 hp hw aux_sym_8407).1
      · rw [Matrix.mul_assoc, Matrix.mul_assoc _ γ.1, aux_sym_7635, Matrix.mul_one, ← Matrix.mul_assoc, aux_sym_7635, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x * J (Fin g) ℤ =
        γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x * γ⁻¹.1) * J (Fin g) ℤ) * γ⁻¹.1ᵀ := by
      conv_lhs => rw [← congrArg₂ (fun A B => A * x * B) aux_sym_7167 aux_sym_4350]
      simp only [Matrix.mul_assoc]
    rw [e1, transpose_mul, transpose_mul γ.1ᵀ, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc _ γ.1, Matrix.mul_assoc _ (γ.1 * y)]
    exact trace_card_le_of_matrix_lem_3 (card_le_of_matrix_lem_7 (card_le_of_matrix_lem_7 aux_le_lem_7728 hx.2) aux_le_lem_7728) hy.2
  · refine ⟨_, (aux_sym_10256 g _ _ n1).1 _ (mem_of_matrix_lem_39 hx), ?_⟩
    have e1 : (aux_sym_9137 (aux_sym_358 T))⁻¹ = -(aux_sym_822 (aux_sym_358 T) * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
      rw [aux_sym_9137, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_822 _), ((l1 g).1 _ hr.1).1, neg_one_mul, mul_neg,
        J_squared, neg_neg])
    rw [e1, aux_sym_9137, aux_eq_lem_13354]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  · have h2 := (aux_sym_4629 _).1 ((aux_iff_lem_2098 m1).1 hx)
    rw [aux_lem_6682 aux_sym_1112 hγ b hs] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hf1 _ _ e) (mulLeftLinearMap _ ℚ (aux_sym_345 γ.1)⁻¹ ∘ₗ aux_sym_9334 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (aux_iff_lem_1656 m1).2 ⟨0, rfl, 0, rfl, _, trivial, _, rfl⟩⟩)
    · rw [LinearMap.comp_apply, aux_eq_lem_14516, zero_smul, add_zero]
      exact (nonsing_inv_mul_cancel_left _ _ hu).symm
    · obtain ⟨_, rfl, _, rfl, v, -, S, e1⟩ := (aux_iff_lem_1656 m1).1 hB'.2
      obtain ⟨v', S', aux_sym_8407, -, aux_sym_6691⟩ := aux_decl_16 m1 aux_sym_1112 hγ b hs hp aux_sym_4629 (e1.symm ▸ hB'.1 :)
      have e2 : aux_sym_10749 ℚ (γ⁻¹.1 * aux_sym_9334 ℤ B) = (aux_sym_345 γ.1)⁻¹ * aux_sym_9334 ℚ (aux_sym_10749 ℚ B) := by rw [eq_of_matrix_lem_329, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, aux_eq_lem_14516, ← (aux_sym_6691 rfl rfl).1]
        exact (aux_sym_6678 m1 hp hw aux_sym_8407).2.1
      · rw [← Matrix.mul_assoc, aux_sym_7635, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x = γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_7167]
    rw [Matrix.mul_one, e1, transpose_mul γ.1ᵀ, transpose_transpose, Matrix.mul_assoc]
    exact trace_card_le_of_matrix_lem_3 (card_le_of_matrix_lem_7 aux_le_lem_7728 hx.2) hy.2
  · refine ⟨_, Submodule.neg_mem _ (aux_sym_6544 x hx).1, ?_⟩
    rw [aux_sym_9137, aux_eq_lem_13354, aux_sym_10749, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
  · have h2 := (aux_sym_4629 _).1 ((aux_iff_lem_1600 m1).1 hx)
    rw [aux_lem_6682 aux_sym_1112 hγ b hs] at h2
    simp only [Matrix.mul_zero, zero_smul, add_zero, aux_eq_zero_lem_1303, mul_zero] at h2
    refine Set.mem_of_eq_of_mem (aux_eq_lem_6813 0 0 0 x).symm (push (hf2 _ _ e) (aux_sym_8803 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (aux_iff_lem_1656 m1).2 ⟨0, rfl, 0, rfl, 0, rfl, _, rfl⟩⟩)
    obtain ⟨_, rfl, _, rfl, _, rfl, S, e1⟩ := (aux_iff_lem_1656 m1).1 hB'.2
    obtain ⟨v', S', aux_sym_8407, -, aux_sym_6691⟩ := aux_decl_16 m1 aux_sym_1112 hγ b hs hp aux_sym_4629 (e1.symm ▸ hB'.1 :)
    refine ⟨?_, aux_sym_8803 ℤ B, fun i j => hB _ _, rfl⟩
    rw [← e1, aux_eq_lem_6813, ← (aux_sym_6691 rfl rfl).2 rfl]
    exact (aux_sym_6678 m1 hp hw aux_sym_8407).2.2
theorem aux_ne_zero_lem_222 (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (g r : ℕ)
    (R : ℕ) (hd : AuxStruct245 g r R) : ∃ f, aux_sym_360 19 R f ∧
    ∀ (𝔥 𝔪 : Lie (g + r)) T (γ : aux_sym_5458 (g + r)) N, AuxNs3229 γ → aux_sym_8668 (aux_sym_345 γ.1) 𝔥 𝔪 → AuxNs4273 𝔪.toSubmodule N → aux_sym_7570 𝔥 T →
      ∃ (z : ℤ) (v : aux_sym_8656 g r ℤ) (S : AuxNs4330 r ℤ), z ≠ 0 ∧ z.natAbs ≤ f N ∧ aux_sym_241 (z : ℚ) 0 (aux_sym_10749 ℚ v) (aux_sym_10749 ℚ S) ∈ 𝔥 := by
  obtain ⟨d1, d2, d3, aux_sym_5663, aux_sym_6133, aux_sym_7310⟩ := id hd
  obtain ⟨f, pf, hf⟩ := aux_exists_lem_101 m1 R hd (q := ⊥) (.inr rfl) bot_le matrix_submodule_lem_2
  refine ⟨_, aux_sym_360.mono ((pf.comp (of_card_lem_71 R (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)))).add (aux_sym_360.const R 1)), fun 𝔥 𝔪 T γ N hγ aux_sym_4629 hm hA => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, 0, 0, one_ne_zero, Nat.le_add_left _ _, ?_⟩
    rw [(aux_lem_4175 _ 0 _ 0 (aux_sym_10749 ℚ 0) 0 (aux_sym_10749 ℚ 0) 0 m1).2 ⟨.inl hr, rfl, (matrixLinearMapDef_9 ℚ).map_zero, (matrixLinearMapDef_9 ℚ).map_zero⟩, aux_eq_zero_lem_727 m1]
    exact 𝔥.zero_mem
  obtain ⟨γ₀, b, s, h0, hs, e⟩ := aux_eq_lem_4700 aux_sym_1112 hγ
  obtain ⟨⟨v₀, s₀, h1, h2⟩, -⟩ := aux_sym_6905 g r T hA.1
  have aux_sym_1323 := aux_lem_23128 aux_sym_1112 (one_mem _) v₀ h1
  obtain ⟨𝔨, c1⟩ := exists_of_det_lem_2 (det_lem_19 aux_sym_1323) 𝔥
  obtain ⟨v, S, h3, -⟩ := aux_decl_16 m1 aux_sym_1112 (one_mem _) v₀ h1 hA.2.1 c1 (((aux_sym_8362 g r).2.2 _ ((aux_sym_3185 g r T hA.1).2.2.2 _ aux_sym_1323).1).2.1 𝔨
    ((((aux_sym_4723 g r _ aux_sym_1323).2.2.2 _ _ c1).2.2 T hA.1).2.1 hA).2.2 h2)
  rw [Matrix.mul_zero, Matrix.zero_mul, aux_sym_4629, e, aux_lem_6682 aux_sym_1112 h0 b hs] at h3
  by_contra hn
  have h4 := push (hf _ _ (aux_lem_18467 hm)) (entryLinearMap ℚ ℚ (aux_sym_7858 g r (.inr (.inr ⟨0, hr⟩))) (aux_sym_7858 g r (.inr (.inr ⟨0, hr⟩))))
    (s := {0}) (fun B hB hB' => by
      obtain ⟨t, -, _, rfl, v', -, S', e1⟩ := (aux_iff_lem_1656 m1).1 hB'.2
      obtain ⟨v, S, aux_sym_8407, aux_sym_6691, -⟩ := aux_decl_16 m1 aux_sym_1112 h0 b hs hA.2.1 (e ▸ aux_sym_4629) (e1.symm ▸ hB'.1 :)
      rw [Matrix.mul_zero, Matrix.zero_mul] at aux_sym_8407 aux_sym_6691
      rw [← e, e1, aux_eq_lem_16242, aux_sym_345, aux_sym_345, ← eq_of_matrix_lem_329, ← eq_of_matrix_lem_329] at aux_sym_6691
      have t1 := (aux_eq_lem_1170 t 0 v' S' ⟨0, hr⟩).symm.trans (congrFun (congrFun e1 _) _)
      by_contra h5
      refine hn ⟨_, aux_sym_9334 ℤ (γ⁻¹.1 * B * γ.1), aux_sym_8803 ℤ (γ⁻¹.1 * B * γ.1), fun h => h5 (Int.cast_eq_zero.2 h),
        Nat.le_succ_of_le (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hB _ _))), ?_⟩
      rw [t1, (aux_eq_lem_14516 t 0 v S).symm.trans (congrArg (aux_sym_9334 ℚ) aux_sym_6691), (aux_eq_lem_6813 t 0 v S).symm.trans (congrArg (aux_sym_8803 ℚ) aux_sym_6691)] at aux_sym_8407
      exact aux_sym_8407) _ ⟨h3, (aux_iff_lem_1656 m1).2 ⟨_, trivial, 0, rfl, _, trivial, _, rfl⟩⟩
  rw [Submodule.span_zero_singleton] at h4
  exact one_ne_zero ((aux_eq_lem_1170 _ _ _ _ _).symm.trans h4)
def auxDef_5228 (g r : ℕ) (c : ℝ) (e : ℕ) : Prop := ∀ (𝔩 : Lie (g + r)) T N, auxDef_12497 c T → aux_sym_5787 𝔩 T → aux_sym_1601 𝔩 N →
  ∃ (q : ℕ) (v₀ : aux_sym_8656 g r ℤ) (s₀ : AuxNs4330 r ℤ) (h_step_24355 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    aux_sym_8668 (aux_sym_175 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_step_24355 𝔩 ∧ aux_sym_237 g r ∈ h_step_24355.normalizer ∧
    (aux_sym_7570 𝔩 T → aux_sym_237 g r ∈ h_step_24355) ∧ AuxNs4273 (aux_decl_421 h_step_24355).toSubmodule ((N + 2) ^ e) ∧ AuxNs4273 (aux_decl_233 h_step_24355) ((N + 2) ^ e) ∧
    AuxNs4273 (aux_decl_287 h_step_24355) ((N + 2) ^ e)
theorem aux_exists_lem_393 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_10256 : aux_sym_3740) (s1 : AuxNs238) (aux_sym_7098 : aux_sym_9301) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014)
    (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (g r : ℕ) {c : ℝ} (hc : 0 < c)
    (R₀ : ℕ) (hB : aux_sym_6058 R₀) (hg : g ≤ R₀) (hr₀ : r ≤ R₀) (hc' : c⁻¹ ≤ R₀) (R : ℕ) (hR : E 9 R₀ ≤ R) :
    ∃ e, Le 55 R e ∧ auxDef_5228 g r c e := by
  have hd : AuxStruct245 g r R := aux_lem_5208 hB hg hr₀ ((aux_sym_3620.aux_le_lem_9176 (by decide) _).trans hR)
  obtain ⟨d1, d2, d3, aux_sym_5663, aux_sym_6133, aux_sym_7310⟩ := id hd
  obtain ⟨aux_sym_6313, pp, hp⟩ := aux_mem_lem_1025 l1 aux_sym_1247 aux_sym_10256 s1 aux_sym_7098 m1 aux_sym_1112 aux_sym_6905 g r hc R₀ hB hg hr₀ hc' R hR
  obtain ⟨f1, aux_sym_3516, hf1⟩ := aux_ne_zero_lem_222 m1 aux_sym_1112 aux_sym_3185 aux_sym_8362 aux_sym_4723 aux_sym_6905 g r R hd
  obtain ⟨𝔭, hp1, hp2⟩ := (aux_sym_8362 g r).2.1
  obtain ⟨fn, aux_sym_2030, hn⟩ := matrix_exists_of_card_lem (aux_sym_6975 (g + r)) R aux_sym_6133 aux_sym_7310
  obtain ⟨aux_sym_4494, pi, hi⟩ := exists_of_submodule_lem m1 R hd (𝔭 := 𝔭.toSubmodule) hp1
  have P0 := (aux_sym_360.aux_decl_6 R).add (pi.comp aux_sym_2030)
  have aux_sym_918 := (aux_sym_360.const R (Fintype.card (aux_sym_6975 g × Fin r))).mul ((of_card_lem_71 R (aux_sym_6975 g × Fin r)).comp (pp.comp P0))
  have aux_sym_3199 := (aux_sym_360.const R (Fintype.card (Fin r × Fin r))).mul ((of_card_lem_71 R (Fin r × Fin r)).comp (pp.comp P0))
  have n0 := aux_sym_360.const R (Fintype.card (aux_sym_6975 g))
  obtain ⟨e, aux_sym_7719, he⟩ := (((aux_sym_360.const R 2).mul ((aux_sym_3516.comp P0).pow 2)).mul ((((aux_sym_360.const R 1).add aux_sym_918).add aux_sym_3199).add
    (n0.mul (n0.mul (((aux_sym_360.const R 1).add aux_sym_918).mul aux_sym_918))))).add pp
  refine ⟨e, aux_sym_7719.mono (by decide), fun 𝔩 T N hT hN hS => ?_⟩
  replace he := he N
  beta_reduce at he
  obtain ⟨γ, 𝔪, hγ, aux_sym_4629, hm⟩ := aux_exists_lem_44 aux_sym_1247 hS
  have aux_sym_576 := ((aux_sym_1112 g r).2.2.1 γ hγ).1
  obtain ⟨γ₀, b₀, s₀, h0, hs₀, eγ⟩ := aux_eq_lem_4700 aux_sym_1112 hγ
  have par : ∀ (𝔨 𝔥 𝔫 : Lie (g + r)) b s M, s.IsSymm → aux_sym_8668 (aux_sym_175 1 b s) 𝔨 𝔥 → aux_sym_8668 (aux_sym_345 γ.1) 𝔥 𝔫 → AuxNs4273 𝔫.toSubmodule M →
      aux_sym_5787 𝔥 T → aux_sym_237 g r ∈ 𝔨.normalizer → _ := fun 𝔨 𝔥 𝔫 b s M hs c1 c2 h1 h2 h3 =>
    hp 𝔨 𝔫 _ γ₀ _ _ M ((hs₀.add hs).add ((aux_lem_19593 b₀ (aux_sym_345 γ₀.1 * b) m1).smul (2 : ℚ)⁻¹)) (by
      have := aux_lem_3477 c1 c2
      rwa [eγ, (((aux_sym_1112 g r).1 ℚ).2.2 _ h0 b₀ s₀).2.1, Matrix.mul_one] at this) h1 ((aux_lem_9197 aux_sym_1112 aux_sym_4723 hs c1 hT.1).1 h2)
      ((aux_sym_10015 aux_sym_1247 m1 aux_sym_9946 hT.1 (-b) hs.neg).1.symm ▸ hT.2.1) h3
  obtain ⟨𝔥, 𝔫, c2, g1, g2, aux_sym_8244, aux_sym_10718⟩ : ∃ 𝔥 𝔫, aux_sym_8668 (aux_sym_345 γ.1) 𝔥 𝔫 ∧ AuxNs4273 𝔫.toSubmodule (N + aux_sym_4494 (fn N)) ∧ aux_sym_7570 𝔥 T ∧
      𝔥 ≤ 𝔩.normalizer ∧ (aux_sym_7570 𝔩 T → 𝔥 ≤ 𝔩) := by
    by_cases hA : aux_sym_7570 𝔩 T
    · exact ⟨𝔩, 𝔪, aux_sym_4629, of_matrix_lem_315 hm (Nat.le_add_right _ _), hA, 𝔩.le_normalizer, fun _ => le_rfl⟩
    obtain ⟨a1, a2, -, aux_sym_6438, -⟩ := (aux_sym_8362 g r).2.2 T hT.1
    refine ⟨𝔩.normalizer ⊓ 𝔭, 𝔪.normalizer ⊓ 𝔭, fun A => and_congr (aux_lem_9751 (det_lem_19 aux_sym_576) aux_sym_4629 A) ?_,
      of_matrix_lem_315 (hi _ _ (hn 𝔪 N hm)) (Nat.le_add_left _ _), ⟨hT.1, fun A h => (hp1 A).1 h.2, Submodule.span_mono
        (Set.image_mono (le_inf ((aux_sym_6438 𝔩 hN.2.1).1 hN) (a2 _ (hp2 T hT.1).1.2.2) :)) a1.2.2⟩, inf_le_left,
      fun h => absurd h hA⟩
    obtain ⟨𝔨, aux_sym_10146⟩ := exists_of_det_lem_2 (det_lem_19 aux_sym_576) 𝔭
    obtain ⟨h_step_22272, aux_sym_10046⟩ := aux_exists_lem_379 (det_lem_19 aux_sym_576) 𝔭
    exact ⟨fun h => (hp1 _).2 (((((aux_sym_4723 g r _ aux_sym_576).2.2.2 _ _ aux_sym_10146).2.2 T hT.1).2.1 (hp2 T hT.1).1).2.1 _ ((aux_sym_10146 A).1 h)),
      fun h => (hp1 _).2 (((((aux_sym_4723 g r _ (aux_sym_4723 g r _ aux_sym_576).1).2.2.2 _ _ (aux_lem_2776 (det_lem_19 aux_sym_576) aux_sym_10046)).2.2 T hT.1).2.1
        (hp2 T hT.1).1).2.1 _ ((aux_sym_10046 A).2 h))⟩
  obtain ⟨z, v, S, z0, aux_sym_7014, aux_sym_619⟩ := hf1 𝔥 𝔫 T γ _ hγ c2 g1 g2
  have aux_sym_2634 : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 z0
  obtain ⟨v0, ev⟩ : ∃ v0, v0 = (z : ℚ)⁻¹ • aux_sym_10749 ℚ v := ⟨_, rfl⟩
  obtain ⟨s0, aux_sym_4847⟩ : ∃ s0, s0 = (2 : ℚ)⁻¹ • (z : ℚ)⁻¹ • aux_sym_10749 ℚ S := ⟨_, rfl⟩
  have hs0 : s0.IsSymm := aux_sym_4847 ▸ ((aux_lem_8514 m1 (g2.2.1 _ aux_sym_619)).2.smul _).smul _
  obtain ⟨𝔨, c1⟩ := aux_exists_lem_379 (det_lem_19 (aux_lem_23128 aux_sym_1112 (one_mem _) v0 hs0)) 𝔥
  have aux_sym_3055 : aux_sym_237 g r ∈ 𝔨 := by
    have := 𝔥.smul_mem (z : ℚ)⁻¹ aux_sym_619
    rw [aux_sym_7385 _ _ _ _ _ m1, inv_mul_cancel₀ aux_sym_2634, smul_zero] at this
    rwa [c1, aux_eq_lem_11648 aux_sym_1112 v0 hs0, ev, aux_sym_4847, smul_inv_smul₀ two_ne_zero]
  have A1 := (aux_lem_9197 aux_sym_1112 aux_sym_4723 hs0 c1 hT.1).2 g2
  obtain ⟨-, a2, a3, -⟩ := aux_sym_6905 g r _ A1.1
  obtain ⟨t1, -, aux_sym_9222, -⟩ := a3 𝔨 A1.2.1 (𝔨.le_normalizer aux_sym_3055)
  obtain ⟨-, u1, aux_sym_8753⟩ := (a2 _ _ _ t1).1.1 (aux_sym_9222 aux_sym_3055 ▸ A1 :)
  obtain ⟨-, aux_sym_1116, aux_sym_8575⟩ := par 𝔨 𝔥 𝔫 v0 s0 _ hs0 c1 c2 g1 ((((aux_sym_8362 g r).2.2 T hT.1).2.2.1 𝔥 g2).1) (𝔨.le_normalizer aux_sym_3055)
  rw [(aux_sym_10015 aux_sym_1247 m1 aux_sym_9946 hT.1 _ hs0.neg).2.1] at u1
  rw [(aux_sym_10015 aux_sym_1247 m1 aux_sym_9946 hT.1 _ hs0.neg).2.2] at aux_sym_8753
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_decl_82 aux_sym_1116 u1
  obtain ⟨d, aux_sym_7311⟩ : ∃ d, aux_sym_4028 T = matrixLinearMapDef v0 + matrixLinearMapDef (aux_sym_10749 ℚ b) + d := ⟨aux_sym_4028 T - _, (add_sub_cancel _ _).symm⟩
  have d1 : aux_sym_4028 T + aux_sym_4062 (-v0) - matrixLinearMapDef (aux_sym_10749 ℚ b) = d := by rw [aux_sym_7311, eq_of_matrix_lem_533, map_neg]; abel
  have d2 : ∀ i j, |d i j| ≤ _ := fun i j => (congrArg abs ((congrFun (congrFun d1 i) j).symm.trans
    (congrArg ((aux_sym_4028 T + aux_sym_4062 (-v0)) i j - ·) (Rat.cast_intCast (b i j))))).trans_le (aux_sym_6691 i j)
  have d3 : (aux_sym_9323 T).map re - (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 (v0 + aux_sym_10749 ℚ b)) d - aux_sym_4062 (s0 + (2 : ℚ)⁻¹ • aux_sym_6869 v0 (aux_sym_10749 ℚ b)) ∈ aux_sym_9204 ℝ (aux_decl_287 𝔨) := by
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem _ (mem_of_matrix_submodule_lem_4 aux_sym_8753 1) (Submodule.smul_mem _ (2 : ℝ)⁻¹
      (mem_of_submodule_lem_44 t1.2.2.2 _ (mem_of_matrix_lem_39 aux_sym_8407) d (d1 ▸ Submodule.sub_mem _ u1 (mem_of_matrix_lem_39 aux_sym_8407)))))
    rw [one_smul, show ∀ y : AuxNs4330 r ℝ, (aux_sym_9323 T + aux_sym_267 y).map re = (aux_sym_9323 T).map re + y from fun _ => rfl, aux_sym_7311]
    simp only [eq_of_matrix_lem_533, map_add, map_neg, eq_of_matrix_lem_110, aux_eq_lem_13702, Rat.cast_inv, Rat.cast_ofNat]
    simp only [aux_eq_lem_16168, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, aux_eq_zero_lem_964]
    module
  obtain ⟨l, aux_sym_5336, aux_sym_5555⟩ := aux_decl_82 aux_sym_8575 d3
  obtain ⟨v1, aux_sym_5830⟩ : ∃ v1, v1 = v0 + aux_sym_10749 ℚ b := ⟨_, rfl⟩
  obtain ⟨s1, aux_sym_8389⟩ : ∃ s1, s1 = s0 + (2 : ℚ)⁻¹ • aux_sym_6869 v0 (aux_sym_10749 ℚ b) + aux_sym_10749 ℚ l := ⟨_, rfl⟩
  have hs1 : s1.IsSymm := aux_sym_8389 ▸ (hs0.add ((aux_lem_19593 _ _ m1).smul _)).add (t1.2.1 _ aux_sym_5336)
  have aux_sym_2416 : aux_sym_175 1 v1 s1 * aux_sym_237 g r * (aux_sym_175 1 v1 s1)⁻¹ ∈ 𝔥 := by
    have := (c1 _).1 (aux_sym_7224 m1 aux_sym_3055 aux_sym_8407 (Submodule.smul_mem _ (2 : ℚ) aux_sym_5336))
    rw [aux_lem_6682 aux_sym_1112 (one_mem _) v0 hs0, Matrix.one_mul] at this
    rw [aux_eq_lem_11648 aux_sym_1112 v1 hs1, aux_sym_5830, aux_sym_8389]
    convert this using 2 <;> module
  have aux_sym_1323 : ((2 * z.natAbs ^ 2 : ℕ) : ℚ) = 2 * z ^ 2 := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have q0 : 0 < 2 * z.natAbs ^ 2 := by positivity
  obtain ⟨V, aux_sym_1850⟩ : ∃ V, matrixLinearMapDef_9 ℚ V = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • v1 := by
    refine ⟨(2 * z) • v + (2 * z ^ 2) • b, ?_⟩
    rw [map_add, map_smul, map_smul, aux_sym_1323, aux_sym_5830, ev]
    show _ • aux_sym_10749 ℚ v + _ • aux_sym_10749 ℚ b = _
    match_scalars <;> field_simp
  obtain ⟨W, is⟩ : ∃ W, matrixLinearMapDef_9 ℚ W = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • s1 := by
    refine ⟨z • S + z • (bᵀ * J (Fin g) ℤ * v - vᵀ * J (Fin g) ℤ * b) + (2 * z ^ 2) • l, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, aux_eq_lem_13800, aux_sym_1323, aux_sym_8389, aux_sym_4847, ev, aux_eq_lem_16168 (_ • _), map_smul,
      LinearMap.smul_apply, ← aux_eq_lem_16168]
    show _ • aux_sym_10749 ℚ S + _ + _ • aux_sym_10749 ℚ l = _
    match_scalars <;> field_simp
  generalize Fintype.card (aux_sym_6975 g × Fin r) * aux_sym_1352 (aux_sym_6975 g × Fin r) (aux_sym_6313 (N + aux_sym_4494 (fn N))) = aux_sym_1090 at he d2
  generalize Fintype.card (Fin r × Fin r) * aux_sym_1352 (Fin r × Fin r) (aux_sym_6313 (N + aux_sym_4494 (fn N))) = M2 at he aux_sym_5555
  have x1 : ∀ i j, |aux_sym_4062 v1 i j| ≤ 1 + aux_sym_1090 := fun i j => by
    have : aux_sym_4062 v1 i j = aux_sym_4028 T i j - d i j := by rw [aux_sym_7311, aux_sym_5830, eq_of_matrix_lem_533, map_add]; simp
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (hT.2.2.1 i j) (d2 i j))
  have aux_sym_9368 : ∀ i j, |aux_sym_4062 s1 i j| ≤ (1 + aux_sym_1090 + M2 + Fintype.card (aux_sym_6975 g) * (Fintype.card (aux_sym_6975 g) * ((1 + aux_sym_1090) * aux_sym_1090)) : ℕ) :=
    fun i j => by
    have h1 := abs_le.1 (aux_sym_5555 i j)
    have h2 := abs_le.1 (card_le_lem_335 x1 d2 i j)
    have h3 := abs_le.1 (hT.2.2.2 i j)
    have h4 : aux_sym_4062 s1 i j = aux_sym_4062 (s0 + (2 : ℚ)⁻¹ • aux_sym_6869 v0 (aux_sym_10749 ℚ b)) i j + l i j := by rw [aux_sym_8389]; simp [aux_sym_4062]
    simp only [← aux_sym_5830, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_apply] at h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [aux_sym_1090.cast_nonneg (α := ℝ)]
  have aux_sym_3129 : ∀ Y ≤ 1 + aux_sym_1090 + M2 + Fintype.card (aux_sym_6975 g) * (Fintype.card (aux_sym_6975 g) * ((1 + aux_sym_1090) * aux_sym_1090)),
      2 * z.natAbs ^ 2 * Y ≤ (N + 2) ^ e := fun Y hY =>
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left aux_sym_7014 2)) hY).trans ((Nat.le_add_right _ _).trans he)
  have hu := det_lem_19 (aux_lem_23128 aux_sym_1112 (one_mem _) v1 hs1)
  obtain ⟨h_step_24355, aux_sym_10146⟩ := aux_exists_lem_379 hu 𝔩
  have aux_sym_9490 := (aux_lem_9751 hu aux_sym_10146 _).2 (aux_sym_8244 aux_sym_2416)
  obtain ⟨aux_sym_2778, y2, h_step_28263⟩ := par h_step_24355 𝔩 𝔪 v1 s1 N hs1 aux_sym_10146 aux_sym_4629 hm hN aux_sym_9490
  have aux_sym_9215 := (Nat.le_add_left _ _).trans he
  have aux_sym_1492 := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  generalize 2 * z.natAbs ^ 2 = q at q0 aux_sym_1492 aux_sym_1850 is aux_sym_3129
  have aux_sym_4960 : (matrixLinearMapDef_9 ℚ W)ᵀ = matrixLinearMapDef_9 ℚ W := by
    rw [is]
    exact hs1.smul _
  refine ⟨q, V, W, h_step_24355, q0, (mul_one q).ge.trans (aux_sym_3129 1 (by omega)), Matrix.ext fun i j => Int.cast_injective (α := ℚ)
      (congrFun (congrFun aux_sym_4960 i) j),
    fun i j => (aux_le_lem_1097 (Y := 1 + aux_sym_1090) aux_sym_1850 (by exact_mod_cast x1) i j).trans (by exact_mod_cast aux_sym_3129 _ (by omega)),
    fun i j => (aux_le_lem_1097 is aux_sym_9368 i j).trans (by exact_mod_cast aux_sym_3129 _ le_rfl), ?_, aux_sym_9490, fun h => (aux_sym_10146 _).2 (aux_sym_10718 h aux_sym_2416),
    of_matrix_lem_315 aux_sym_2778 aux_sym_9215, of_matrix_lem_315 y2 aux_sym_9215, of_matrix_lem_315 h_step_28263 aux_sym_9215⟩
  rw [← inv_smul_smul₀ aux_sym_1492 v1, ← inv_smul_smul₀ aux_sym_1492 s1, ← aux_sym_1850, ← is] at aux_sym_10146
  exact aux_sym_10146
theorem le_of_card_lem_5 (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (g r R : ℕ) (d1 : Fintype.card (aux_sym_6975 g) ≤ R) : ∃ f, aux_sym_360 22 R f ∧ ∀ ε 𝔥 B L (𝔨 : Lie (g + r)) (q X : ℕ) (V : aux_sym_8656 g r ℚ)
    (W : AuxNs4330 r ℚ), AuxNs2322 𝔥 B L → 0 < q → q ≤ X → aux_sym_4484 X V → aux_sym_4484 X W → W.IsSymm →
      aux_sym_8668 (aux_sym_175 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) (mk ε 𝔥 B L) 𝔨 → AuxNs4273 𝔥.toSubmodule X → AuxNs4273 B X → AuxNs4273 L X →
      AuxNs4273 𝔨.toSubmodule (f X) := by
  have n0 := aux_sym_360.const R (Fintype.card (aux_sym_6975 g))
  have aux_sym_4725 := (aux_sym_360.aux_decl_6 R).mul (aux_sym_360.aux_decl_6 R)
  have aux_sym_5959 := (aux_sym_360.const R 2).mul (aux_sym_360.aux_decl_6 R)
  have aux_sym_6145 := fun {j f} (h : aux_sym_360 j R f) => (aux_sym_360.const R 2).mul ((n0.pow 2).mul ((aux_sym_360.aux_decl_6 R).mul h))
  have P := (((((aux_sym_5959.mul (aux_sym_360.aux_decl_6 R)).mul (aux_sym_360.aux_decl_6 R)).add (aux_sym_5959.mul (n0.mul aux_sym_4725))).add (aux_sym_5959.mul (aux_sym_6145 (aux_sym_360.aux_decl_6 R)))).add (aux_sym_6145 (n0.mul aux_sym_4725))).add
    (aux_sym_5959.mul aux_sym_5959)
  refine ⟨_, (P.add (n0.mul (P.mul (aux_sym_360.const R 1)))).mono, fun ε 𝔥 B L 𝔨 q X V W t q0 aux_sym_1323 hV hW hs aux_sym_4629 s0 s1 s2 A hA => ?_⟩
  have hs' := hs.smul (q : ℚ)⁻¹
  have hu := det_lem_19 (aux_lem_23128 aux_sym_1112 (one_mem _) ((q : ℚ)⁻¹ • V) hs')
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  have aux_sym_1492 := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  have aux_sym_8729 : 1 ≤ X := q0.trans_le aux_sym_1323
  beta_reduce
  generalize aux_sym_5944 : 2 * X * X * X + _ + _ + _ + _ = Z
  let N := Submodule.span ℚ {A ∈ 𝔨.toSubmodule | aux_sym_4484 (Z + Fintype.card (aux_sym_6975 g) * (Z * 1)) A}
  let Φ := auxDef_9545 (aux_sym_175 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) ∘ₗ linearMapDef_123 ℚ m1
  have key : ∀ k : ℕ, k ≤ 1 → (ε = false → (k : ℚ) = 0) → ∀ a ∈ 𝔥, ∀ v ∈ B, ∀ S ∈ L, aux_sym_4484 X a → aux_sym_4484 X v → aux_sym_4484 X S →
      Φ (k, a, v, S) ∈ N := fun k hk hε a ha v aux_sym_6589 S hS ia aux_sym_1850 is => by
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (show 2 * q * q ≠ 0 by positivity))]
    refine Submodule.subset_span ⟨𝔨.smul_mem _ ((aux_sym_4629 _).1 ((hm _).2 ⟨k, hε, a, ha, v, aux_sym_6589, S, hS, rfl⟩)), ?_⟩
    have e : ((2 * q * q : ℕ) : ℚ) • Φ (k, a, v, S) = aux_sym_241 ((2 * q * q * k : ℕ) : ℚ) (((2 * q * q : ℕ) : ℚ) • a)
        (((2 * q * q : ℕ) : ℚ) • v - ((2 * q : ℕ) : ℚ) • (a * V) + ((2 * q * k : ℕ) : ℚ) • V)
        (((2 * q * q : ℕ) : ℚ) • S + ((2 * q : ℕ) : ℚ) • aux_sym_6869 V v - aux_sym_6869 V (a * V) + ((2 * q * (2 * k) : ℕ) : ℚ) • W) := by
      refine (congrArg _ (aux_lem_19807 aux_sym_1112 (one_mem _) _ hs' k (t.1 a ha) v S)).trans ?_
      rw [aux_sym_7385 _ _ _ _ _ m1]
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, aux_eq_lem_16168, map_smul, LinearMap.smul_apply]
      congr 1
      · push_cast
        ring
      · match_scalars <;> field_simp
      · match_scalars <;> field_simp
    have aux_sym_8407 : 2 * q * q * X ≤ 2 * X * X * X := by gcongr
    have aux_sym_6691 : 2 * q * q * k ≤ 2 * X * X * X := by gcongr; omega
    have aux_sym_5404 : ∀ Y, 2 * q * Y ≤ 2 * X * Y := fun Y => by gcongr
    have aux_sym_9087 : 2 * q * (2 * k) * X ≤ 2 * X * (2 * X) := by
      rw [mul_assoc (2 * q), mul_assoc 2 k]
      gcongr
      exact mul_le_of_le_one_left' hk
    have aux_sym_7089 : 2 * q * k * X ≤ 2 * X * (2 * X) := le_trans (by gcongr; omega) aux_sym_9087
    have aux_sym_10120 := aux_sym_4484.mul (m := aux_sym_6975 g) ia hV
    rw [e]
    exact card_lem_102 (by omega) ((ia.smul _).mono (by omega))
      (((((aux_sym_1850.smul _).mono aux_sym_8407).aux_sym_60 ((aux_sym_10120.smul _).mono (aux_sym_5404 _))).add ((hV.smul _).mono aux_sym_7089)).mono (by omega))
      ((((((is.smul _).mono aux_sym_8407).add (((card_lem_76 hV aux_sym_1850).smul _).mono (aux_sym_5404 _))).aux_sym_60 (card_lem_76 hV aux_sym_10120)).add
        ((hW.smul _).mono aux_sym_9087)).mono (by omega))
  rw [← eq_of_det_lem_62 hu A] at hA ⊢
  obtain ⟨c, hc, a, ha, v, aux_sym_6589, S, hS, e⟩ := (hm _).1 ((aux_sym_4629 _).2 hA)
  have aux_sym_5270 := key 0 zero_le_one fun _ => Nat.cast_zero
  have : Φ (c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S)) ∈ N := by
    rw [map_add, map_add, map_add, map_smul]
    refine N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_
    · cases ε
      · rw [hc rfl, zero_smul]
        exact N.zero_mem
      · exact N.smul_mem _ (key 1 le_rfl nofun 0 𝔥.zero_mem 0 B.zero_mem 0 L.zero_mem matrix_lem_54 matrix_lem_54 matrix_lem_54)
    · exact N.span_eq.le (push s0 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => aux_sym_5270 _ h2 0 B.zero_mem 0 L.zero_mem ⟨Z, h1, rfl⟩ matrix_lem_54 matrix_lem_54) a ha)
    · exact N.span_eq.le (push s1 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => aux_sym_5270 0 𝔥.zero_mem _ h2 0 L.zero_mem matrix_lem_54 ⟨Z, h1, rfl⟩ matrix_lem_54) v aux_sym_6589)
    · exact N.span_eq.le (push s2 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)
        (fun Z h1 h2 => aux_sym_5270 0 𝔥.zero_mem 0 B.zero_mem _ h2 matrix_lem_54 matrix_lem_54 ⟨Z, h1, rfl⟩) S hS)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at this
  rw [e]
  exact this
theorem le_of_card_lem_16 (aux_sym_1247 : AuxNs459) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_3185 : auxDef_11251) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (g r : ℕ) {c : ℝ} (R : ℕ)
    (d1 : Fintype.card (aux_sym_6975 g) ≤ R) (ms : ∃ e, Le 55 R e ∧ auxDef_5228 g r c e) :
    ∃ f, aux_sym_360 58 R f ∧ ∀ (𝔩 : Lie (g + r)) T N, auxDef_12497 c T → aux_sym_1601 𝔩 N → aux_sym_5787 𝔩 T → (aux_sym_7570 𝔩 T → AuxNs4273 𝔩.toSubmodule (f N)) ∧
      ∃ h_step_24355 : Lie (g + r), AuxNs4273 h_step_24355.toSubmodule (f N) ∧ h_step_24355 ≤ 𝔩 ∧ aux_sym_5787 h_step_24355 T ∧ aux_sym_179 h_step_24355 T = aux_sym_179 𝔩 T ∧
        ∀ 𝔲, aux_decl_215 g 𝔲 ≤ 𝔩 → aux_decl_215 g 𝔲 ≤ h_step_24355 := by
  obtain ⟨e, aux_sym_7719, he⟩ := ms
  obtain ⟨f, pf, hf⟩ := le_of_card_lem_5 m1 aux_sym_1112 g r R d1
  refine ⟨_, (pf.comp ⟨e, aux_sym_7719, fun _ => le_rfl⟩).mono, fun 𝔩 T N hT hS hN => ?_⟩
  obtain ⟨q, v, s, 𝔨, q0, aux_sym_1323, hs, aux_sym_6589, hs', aux_sym_4629, hw, hA, s0, s1, s2⟩ := he 𝔩 T N hT hN hS
  have aux_sym_9366 := aux_lem_23128 aux_sym_1112 (one_mem _) ((q : ℚ)⁻¹ • aux_sym_10749 ℚ v) ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have hu := det_lem_19 aux_sym_9366
  obtain ⟨pq', aux_sym_6327, -, aux_sym_10106⟩ := aux_sym_4723 g r _ aux_sym_9366
  have n1 := (((aux_sym_4723 g r _ pq').2.2.2 _ _ (aux_lem_2776 hu aux_sym_4629)).2.2 T hT.1).1 hN
  obtain ⟨-, -, a3, -⟩ := aux_sym_6905 g r _ n1.1
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨aux_sym_6544, aux_sym_3055, -⟩ := aux_sym_8421 n1
  have key := fun ε 𝔪 c => hf ε _ _ _ 𝔪 q _ _ _ t1 q0 aux_sym_1323 ⟨v, by exact_mod_cast aux_sym_6589, rfl⟩ ⟨s, by exact_mod_cast hs', rfl⟩
    (hs.map _) c s0 s1 s2
  obtain ⟨h_step_24355, c2⟩ := exists_of_det_lem_2 hu (mk false (aux_decl_421 𝔨) (aux_decl_233 𝔨) (aux_decl_287 𝔨))
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ t1
  have aux_sym_2416 := ((a3 _ aux_sym_6544.2.1 (mem_of_submodule_lem_47 m1 t1 false)).2.2.2 aux_sym_6544).2.1
  rw [e0, e1, e2, ← aux_sym_3055] at aux_sym_2416
  have aux_sym_8407 := (aux_sym_10106 _ _ c2).2.2 _ n1.1
  have aux_sym_6691 := ((aux_sym_10106 _ _ aux_sym_4629).2.2 _ n1.1).2.2.1
  rw [aux_eq_lem_14895 aux_sym_1247 aux_sym_3185 aux_sym_4723 aux_sym_9366 hT.1] at aux_sym_8407 aux_sym_6691
  refine ⟨fun h => key true 𝔩 (aux_sym_9222 (hA h) ▸ aux_sym_4629 :), h_step_24355, key false h_step_24355 c2, (iff_of_det_lem_3 hu c2 aux_sym_4629).1 t2, aux_sym_8407.1 aux_sym_6544,
    by rw [← aux_sym_8407.2.2.1, aux_sym_2416, aux_sym_6691], fun 𝔲 h => (iff_of_det_lem_3 hu (aux_sym_6327 𝔲) c2).1 fun A hA => ?_⟩
  obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (aux_iff_lem_1600 m1).2 ((iff_of_det_lem_3 hu (aux_sym_6327 𝔲) aux_sym_4629).2 h hA), rfl⟩
theorem aux_lem_8299 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_10256 : aux_sym_3740) (s1 : AuxNs238) (aux_sym_7098 : aux_sym_9301) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef)
    (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) : auxDef_723 := fun g r _ hc R₀ hB hg hr hc' =>
  (aux_exists_lem_393 l1 aux_sym_1247 aux_sym_10256 s1 aux_sym_7098 m1 aux_sym_1112 aux_sym_9946 aux_sym_3185 aux_sym_8362 aux_sym_4723 aux_sym_6905 g r hc R₀ hB hg hr hc' _ le_rfl).imp fun _ h => ⟨aux_sym_3620.aux_sym_302 hB h.1.mono, h.2⟩
theorem aux_lem_23676 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_10256 : aux_sym_3740) (s1 : AuxNs238) (aux_sym_7098 : aux_sym_9301) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014)
    (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) : traceSubmoduleComplexDef_2 := by
  intro g r c hc R₀ hB hg hr hc'
  have hd : AuxStruct245 g r (E 9 R₀) := aux_lem_5208 hB hg hr (aux_sym_3620.aux_le_lem_9176 (by decide) _)
  obtain ⟨f, pf, hf⟩ := le_of_card_lem_16 aux_sym_1247 m1 aux_sym_1112 aux_sym_3185 aux_sym_4723 aux_sym_6905 g r _ hd.1
    (aux_exists_lem_393 l1 aux_sym_1247 aux_sym_10256 s1 aux_sym_7098 m1 aux_sym_1112 aux_sym_9946 aux_sym_3185 aux_sym_8362 aux_sym_4723 aux_sym_6905 g r hc R₀ hB hg hr hc' _ le_rfl)
  obtain ⟨e, aux_sym_7719, he⟩ := (of_card_lem_71 _ (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) hd.2.2.2.2.2).comp pf
  refine ⟨e, aux_sym_3620.aux_sym_302 hB (aux_sym_7719.mono (by decide)), fun 𝔥 T N hT hA hS => ?_⟩
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := aux_decl_343 ((hf 𝔥 T N hT hS (((aux_sym_8362 g r).2.2 T hT.1).2.2.1 𝔥 hA).1).1 hA)
  have b : (aux_sym_1352 (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) (f N) : ℤ) ≤ (N + 2) ^ e := by exact_mod_cast he N
  have e1 : ∀ B : AuxNs196 (g + r) ℤ, toC (aux_sym_345 B) = aux_sym_10749 ℂ B := eq_of_matrix_lem_758 ℂ
  have aux_sym_5336 : Submodule.span ℂ (Set.range fun k => aux_sym_10749 ℂ (h k)) ≤ aux_sym_13 𝔥 := Submodule.span_le.2
    (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, h3 k, e1 _⟩)
  have aux_sym_5555 : ∀ Y, (∀ k, matrixLinearMapDef_14 ℂ (aux_sym_10749 ℂ (l k)) ⬝ᵥ matrixLinearMapDef_14 ℂ Y = 0) → Y ∈ Submodule.span ℂ (Set.range fun k => aux_sym_10749 ℂ (h k)) :=
    fun Y hY => by
      rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℂ).2 h1), (h4 ℂ Y).2 hY]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e1]
  exact ⟨h, fun k => (l k)ᵀ, fun k i j => ⟨(h2 k i j).1.trans b, (h2 k j i).2.trans b⟩,
    le_antisymm (fun Y hY => aux_sym_5555 Y ((h4 ℂ Y).1 hY)) aux_sym_5336, fun Y => ⟨fun hY k => (aux_eq_lem_5330 _ _).symm.trans ((h4 ℂ Y).1 hY k),
      fun hY => aux_sym_5336 (aux_sym_5555 Y fun k => (aux_eq_lem_5330 _ _).trans (hY k))⟩⟩
end aux_sym_2832.aux_sym_6390
