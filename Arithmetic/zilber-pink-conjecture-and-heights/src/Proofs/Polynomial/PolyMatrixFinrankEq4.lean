import Proofs.Matrix.MatrixSubmoduleAlgHomDefs
import Proofs.Matrix.MatrixSubmoduleLinearMapEq39
import Proofs.Matrix.MatrixDetRingHom31

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.T
open Matrix Complex aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 aux_sym_6671.aux_sym_2902.AuxNs2056 aux_sym_2832.LT.AuxNs4376 AuxNs6218
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_2941 aux_sym_5458 aux_sym_5808)
open aux_sym_2832 (aux_sym_5776 aux_sym_2836 aux_sym_8626 auxDef_2505 low aux_sym_10858 aux_sym_358)
open aux_sym_2832.AuxNs5361 (aux_eq_lem_11550 aux_eq_lem_1984 aux_eq_lem_7029 aux_iff_lem_429 aux_iff_lem_94 aux_eq_lem_10105)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_lem_9259 {R : Type} [CommRing R] (A B : AuxNs196 (g + r) R) : aux_sym_8626 (aux_sym_5776 A B) = aux_sym_6886 g R (aux_sym_8626 A, aux_sym_8626 B) := aux_eq_lem_11720 fun u v => by
  have aux_sym_9982 : ∀ u, Sum.map (Fin.castAdd (r + r)) (Fin.castAdd (r + r)) (aux_sym_2832.aux_sym_7858 g g u) = auxDef_13620 g r g r
      (Sum.map (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) u) := by
    rintro ((a | a) | (a | a)) <;> simp [aux_sym_2832.aux_sym_7858, aux_sym_526, aux_sym_8757, aux_sym_2559, aux_sym_2345]
  rw [aux_sym_8626, submatrix_apply, aux_sym_9982, aux_sym_9982, aux_sym_6658]
  rcases u with u | u <;> rcases v with v | v <;> rfl
def linearMapDef_80 (R : Type) [CommRing R] : AuxNs196 (g + r) R →ₗ[R] AuxNs196 ((g + g) + (r + r)) R :=
  ⟨⟨aux_sym_5776 0, fun A B => by rw [aux_eq_lem_11550, add_zero]⟩, fun c A => by rw [aux_eq_lem_7029, smul_zero]; rfl⟩
def linearMapDef_8 : AuxNs196 (g + r) ℚ →ₗ⁅ℚ⁆ AuxNs196 ((g + g) + (r + r)) ℚ where
  toLinearMap := linearMapDef_80 ℚ
  map_lie' {A B} := show aux_sym_5776 0 (A * B - B * A) = aux_sym_5776 0 A * aux_sym_5776 0 B - aux_sym_5776 0 B * aux_sym_5776 0 A by
    rw [aux_eq_lem_10236, aux_eq_lem_10236, aux_eq_lem_1984, sub_self]
theorem aux_eq_lem_12157 (A : AuxNs196 (g + r) ℚ) : aux_sym_2832.toC (linearMapDef_8 A) = aux_sym_5776 0 (aux_sym_2832.toC A) :=
  (aux_sym_2832.AuxNs5361.aux_eq_lem_5555 0 A).trans (congrArg (aux_sym_5776 · _) (Matrix.map_zero _ Rat.cast_zero))
theorem complex_eq_lem_299 (𝔩 : aux_sym_9078.Lie (g + r)) : aux_sym_2832.aux_sym_13 (𝔩.map linearMapDef_8) = (aux_sym_2832.aux_sym_13 𝔩).map (linearMapDef_80 ℂ) := by
  rw [aux_sym_2832.aux_sym_13, aux_sym_2832.aux_sym_13, Submodule.map_span, Set.image_image]
  exact congrArg _ ((Set.image_image _ _ _).trans (Set.image_congr' aux_eq_lem_12157))
theorem aux_eq_lem_4582 (𝔩 : aux_sym_9078.Lie (g + r)) (s T : aux_sym_3628 (g + r)) : aux_sym_2832.aux_sym_5355 (𝔩.map linearMapDef_8) (aux_sym_2836 s T) = aux_sym_2832.aux_sym_5355 𝔩 T := by
  let β : aux_sym_3628 (g + r) →ₗ[ℂ] aux_sym_3628 ((g + g) + (r + r)) := (reindexLinearEquiv ℂ ℂ (aux_sym_2832.aux_sym_6586 g r g r) (aux_sym_2832.aux_sym_6586 g r g r)).toLinearMap ∘ₗ
    ⟨⟨fun Δ => fromBlocks 0 0 0 Δ, fun _ _ => by simp [fromBlocks_add]⟩, fun _ _ => by simp [fromBlocks_smul]⟩
  have : aux_sym_2832.aux_sym_5617 (𝔩.map linearMapDef_8) (aux_sym_2836 s T) = (aux_sym_2832.aux_sym_5617 𝔩 T).map β := by
    rw [aux_sym_2832.AuxNs5361.aux_eq_lem_5767, aux_sym_2832.AuxNs5361.aux_eq_lem_5767, complex_eq_lem_299, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext (aux_sym_2832.AuxNs5361.eq_of_complex_lem_885 s T))
  exact (congrArg (fun U : Submodule ℂ _ => Module.finrank ℂ U) this).trans (Submodule.equivMapOfInjective β
    (fun _ _ h => (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2) _).finrank_eq.symm
theorem aux_eq_lem_5242 {A B : AuxNs196 (g + r) ℚ} (a : auxDef_2505 A) (b : auxDef_2505 B) :
    aux_sym_2941 (A * B - B * A) ∧ ∀ j, (A * B - B * A) *ᵥ low ℚ g j = (0 : ℚ) • low ℚ g j := ⟨aux_lem_4959 a.1 b.1, fun j => by
  obtain ⟨-, c, a⟩ := a
  obtain ⟨-, d, b⟩ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self, zero_smul]⟩
def auxDef_2836 (g r : ℕ) : aux_sym_9078.Lie (g + r) where
  carrier := {A | aux_sym_2941 A ∧ ∀ j, A *ᵥ low ℚ g j = (0 : ℚ) • low ℚ g j}
  zero_mem' := ⟨(matrixSubmoduleDef_12 _ ℚ).zero_mem, fun j => by rw [zero_mulVec, zero_smul]⟩
  add_mem' a b := ⟨(matrixSubmoduleDef_12 _ ℚ).add_mem a.1 b.1, fun j => by rw [add_mulVec, a.2, b.2, zero_smul, add_zero]⟩
  smul_mem' c _ a := ⟨(matrixSubmoduleDef_12 _ ℚ).smul_mem c a.1, fun j => by rw [smul_mulVec, a.2, zero_smul, smul_zero]⟩
  lie_mem' a b := aux_eq_lem_5242 ⟨a.1, 0, a.2⟩ ⟨b.1, 0, b.2⟩
theorem aux_lem_16164 {A : AuxNs196 (g + r) ℚ} (a : A ∈ auxDef_2836 g r) : auxDef_2505 (linearMapDef_8 A) :=
  ⟨aux_iff_lem_429.2 ⟨(matrixSubmoduleDef_12 _ ℚ).zero_mem, a.1⟩, 0, (aux_iff_lem_94 0).2 ⟨(auxDef_2836 g r).zero_mem.2, a.2⟩⟩
theorem aux_lem_4089 (B : AuxNs6218 g) {x : B.P r} (m : x.1 ∈ aux_sym_10858 g r) : B.aux_decl_311 x ∈ B.E.X ↔ x.2 ∈ B.D.X :=
  (B.aux_sym_10405.2.1 _ _).trans (and_iff_right (B.aux_sym_10830.2.2.2.2.1.1 m.2))
theorem aux_iff_lem_69 {B : AuxNs6218 g} {𝔩 : aux_sym_9078.Lie (g + r)} {a : aux_sym_3583 B.E.n ℚ} :
    a ∈ Submodule.span ℚ {a : aux_sym_3583 B.E.n ℚ | ∃ A ∈ 𝔩, aux_sym_8626 A = B.ρ fun i => a (B.e (.inl i))} ↔
      ∃ A ∈ 𝔩, aux_sym_8626 A = B.ρ fun i => a (B.e (.inl i)) := ⟨fun h => by
  induction h using Submodule.span_induction with
  | mem a h => exact h
  | zero => exact ⟨0, zero_mem _, (map_zero B.ρ).symm⟩
  | add a a' _ _ h h' =>
    obtain ⟨A, u, v⟩ := h
    obtain ⟨A', u', v'⟩ := h'
    exact ⟨A + A', add_mem u u', (congrArg₂ (· + ·) v v').trans (map_add B.ρ _ _).symm⟩
  | smul c a _ h =>
    obtain ⟨A, u, v⟩ := h
    exact ⟨c • A, 𝔩.smul_mem c u, (congrArg (c • ·) v).trans (map_smul B.ρ _ _).symm⟩, fun h => Submodule.subset_span h⟩

variable (l : aux_sym_2832.aux_sym_3875)
include l
theorem aux_iff_lem_1297 {A : AuxNs196 (g + r) ℚ} : A ∈ LieSubalgebra.lieSpan ℚ _ {A : AuxNs196 (g + r) ℚ | auxDef_2505 A ∧ aux_sym_8626 A = 0} ↔ auxDef_2505 A ∧ aux_sym_8626 A = 0 := by
  obtain ⟨𝔭, h, -⟩ := (l.fld_1691 g r).2.1
  have q := (l.aux_sym_1008 g r).1 ℚ
  let W : aux_sym_9078.Lie (g + r) :=
    { carrier := {A | auxDef_2505 A ∧ aux_sym_8626 A = 0}
      zero_mem' := ⟨(h _).1 (zero_mem _), rfl⟩
      add_mem' := fun a b => ⟨(h _).1 (add_mem ((h _).2 a.1) ((h _).2 b.1)), (congrArg₂ (· + ·) a.2 b.2).trans (add_zero _)⟩
      smul_mem' := fun c _ a => ⟨(h _).1 (𝔭.smul_mem c ((h _).2 a.1)), (congrArg (c • ·) a.2).trans (smul_zero _)⟩
      lie_mem' := fun {A B} a b => ⟨(h _).1 (𝔭.lie_mem ((h _).2 a.1) ((h _).2 b.1)), by
        obtain ⟨⟨s, c, t⟩, u⟩ := a
        obtain ⟨⟨s', c', t'⟩, -⟩ := b
        obtain ⟨a, v, S, z, -, rfl⟩ := ((l.aux_sym_1008 g r).2.1 ℚ A (-c)).1 ⟨s, fun j => by rw [neg_neg, t]⟩
        obtain ⟨a', v', S', z', -, rfl⟩ := ((l.aux_sym_1008 g r).2.1 ℚ B (-c')).1 ⟨s', fun j => by rw [neg_neg, t']⟩
        rw [(q _ 0 0 _ 0 _ 0 _ 0).2.2.1] at u
        rw [Ring.lie_def, (q _ _ 0 _ _ _ _ _ _).2.2.2.2 z z', (q _ 0 0 _ 0 _ 0 _ 0).2.2.1, u, mul_zero, zero_mul, sub_self]⟩ }
  exact ⟨fun m => (LieSubalgebra.lieSpan_le (K := W)).2 subset_rfl m, fun m => LieSubalgebra.subset_lieSpan m⟩
theorem aux_mem_lem_2225 {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) : aux_sym_2832.aux_sym_5787 (auxDef_2836 g r) T ∧ ∀ T' ∈ aux_sym_10858 g r, T' ∈ aux_sym_2832.aux_sym_179 (auxDef_2836 g r) T := by
  have a := fun T h => ((l.fld_1691 g r).2.2 T h).1
  refine ⟨(((l.fld_1691 g r).2.2 T h).2.2.2.1 (auxDef_2836 g r) fun A a => ⟨a.1, 0, a.2⟩).2 fun A u => (LieSubalgebra.mem_normalizer_iff _ _).2
    fun B b => aux_eq_lem_5242 ((a T h).2.1 A u) ⟨b.1, 0, b.2⟩, fun T' h' => ⟨h', aux_sym_2832.AuxNs5361.aux_lem_3956.2 fun f => ?_⟩⟩
  have s := fun T h => ((a T h).2.1 _ (aux_sym_2832.AuxNs5361.aux_lem_3956.1 (a T h).2.2 f)).1
  have e : ∀ T ∈ aux_sym_10858 g r, ∀ j, (aux_sym_2832.aux_sym_8744 T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT j =>
    (aux_sym_2832.AuxNs5361.aux_sym_3911 _ _ j).2 fun y => by
      rw [Matrix.map_apply, (aux_sym_2832.AuxNs5361.aux_sym_3911 _ _ j).1 ((((l.aux_sym_8447 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
  rw [Matrix.map_sub f f.map_sub]
  exact ⟨(matrixSubmoduleDef_12 _ ℚ).sub_mem (s _ h') (s _ h), fun j => by rw [sub_mulVec, e T h, e T' h', sub_self, zero_smul]⟩
theorem aux_eq_lem_8381 {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) : aux_sym_8626 (aux_sym_2832.aux_sym_8744 T) = (aux_sym_9078.aux_sym_822 (aux_sym_358 T)).map ofReal := by
  rw [(l.aux_sym_8447 g r T h).2.2.1]
  exact ((l.aux_sym_1008 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1

variable {B B' : AuxNs6218 g} {B₂ : AuxNs6218 (g + g)} {E₂ : AuxStruct54} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.aux_sym_9779.n → AuxNs196 g ℤ} {b' : Fin B'.aux_sym_9779.n → AuxNs196 g ℤ} {b₂ : Fin B₂.aux_sym_9779.n → AuxNs196 (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ} (h : aux_sym_8736 e e₂ b b' b₂ Λ)
include h
theorem aux_sym_8736.aux_decl_311 {x : B.P r} {x' : B'.P r} (m : x.1 ∈ aux_sym_10858 g r) (m' : x'.1 ∈ aux_sym_10858 g r) :
    B₂.aux_decl_311 (r := r + r) (aux_sym_2836 x.1 x'.1, aux_sym_297 e x.2 x'.2) = Λ.map (Int.cast : ℤ → ℝ) *ᵥ aux_sym_5035 e₂ (B.aux_decl_311 x) (B'.aux_decl_311 x') := by
  have m₂ := (aux_iff_lem_1123 _ _).2 ⟨m, m'⟩
  have c : aux_sym_9078.aux_sym_822 (aux_sym_358 (aux_sym_2836 x.1 x'.1)) = aux_sym_6886 g ℝ (aux_sym_9078.aux_sym_822 (aux_sym_358 x.1), aux_sym_9078.aux_sym_822 (aux_sym_358 x'.1)) := Matrix.map_injective ofReal_injective (by
    dsimp only
    rw [← aux_eq_lem_8381 l m₂, aux_eq_lem_13227 l.aux_sym_8447 _ _ m₂, aux_lem_9259, aux_eq_lem_8381 l m, aux_eq_lem_8381 l m', aux_lem_29793 _ ofReal_zero])
  rw [h.m₂.aux_sym_822 (aux_sym_358 _) m₂.2, h.m.aux_sym_822 (aux_sym_358 _) m.2, h.m'.aux_sym_822 (aux_sym_358 _) m'.2, ← Prod.smul_mk, map_smul] at c
  exact (h.iff.2 ⟨smul_right_injective _ two_ne_zero c, rfl⟩).symm
theorem aux_sym_8736.aux_sym_9606 {y} (m : y ∈ E₂.X) : Λ.map (Int.cast : ℤ → ℝ) *ᵥ y ∈ B₂.E.X := by
  obtain ⟨a, d, a', d', rfl⟩ := aux_sym_1139 (e₂ := e₂) y
  rw [aux_iff_lem_1557 h.p₂, aux_iff_lem_1557 B.aux_sym_10405, aux_iff_lem_1557 B'.aux_sym_10405] at m
  obtain ⟨τ, t, rfl⟩ := h.m.bij.2.2 m.1.1
  obtain ⟨τ', t', rfl⟩ := h.m'.bij.2.2 m.2.1
  obtain ⟨u, v, -⟩ := (l.fld_558 g 0).2.1 τ t 0 0 isSymm_zero
  obtain ⟨u', v', -⟩ := (l.fld_558 g 0).2.1 τ' t' 0 0 isSymm_zero
  rw [← v, ← v']
  exact h.aux_decl_311 l (x := (_, d)) (x' := (_, d')) u u' ▸ (aux_lem_4089 B₂ ((aux_iff_lem_1123 _ _).2 ⟨u, u'⟩)).2 ((h.p.2.1 _ _).2 ⟨m.1.2, m.2.2⟩)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat) in
theorem aux_sym_8736.den (G : aux_sym_2832.AuxStruct184) (x : AuxStruct44) (aux_sym_10448 : aux_sym_5618) : ∃ c : ℕ, ∀ U N y, E₂.aux_sym_5787 U y → E₂.AuxNs313 U N →
    ∃ N' ≤ (N + 2) ^ c, B₂.E.AuxNs313 (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨c, PP, hc, R⟩ := x.red E₂
  obtain ⟨a, ha⟩ := aux_sym_10448 B₂.E
  choose C1 h1 using fun P : aux_sym_5527 E₂.n => aux_sym_463.aux_sym_1650 x.aux_sym_1650 P hc
  obtain ⟨A, hA⟩ := (Set.finite_range fun p : _ × _ => (Λ p.1 p.2).natAbs).bddAbove
  obtain ⟨k, hk⟩ := aux_sym_5562.aux_decl_11 ((C E₂.n * (C A * (C (PP.sup C1) * .X ^ 2)) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun U N y o d => ?_⟩
  obtain ⟨γ, hγ, P, hP, q⟩ := R y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 t o).1
  have s := aux_sym_5562.mono (Y := PP.sup C1 * N ^ 2) (h1 P _ _ N q o' (aux_sym_122.aux_lem_17073 t d)).1 (by gcongr; exact Finset.le_sup hP)
  obtain ⟨N', nb, aux_sym_9054⟩ := (ha _ (E₂.n * (A * (PP.sup C1 * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (aux_sym_5562.aux_sym_294 s fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (aux_sym_122.aux_eq_lem_11509 _ _).symm, fun i => aux_sym_5562.aux_sym_2926 (fun j => by
      rw [← Int.natCast_natAbs]; exact_mod_cast hA ⟨(i, j), rfl⟩) v⟩))).1 _
    (h.aux_sym_8738.aux_sym_9307 (fun w => by rw [eq_of_matrix_lem_420, h.aux_sym_1028]) (h.aux_sym_9606 l o'.1) o')
  obtain ⟨η, i, j⟩ := h.aux_decl_416 G.f.fld_267 G.f.fld_1768 x.lv (inv_mem hγ)
  refine ⟨N', nb.trans (hk _), ?_⟩
  convert aux_sym_122.aux_lem_17073 i aux_sym_9054 using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (aux_sym_5088 γ⁻¹), show aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 from (aux_eq_lem_10532 γ).2, one_mulVec]
theorem aux_sym_8736.aux_sym_62 (ρ' : B'.ρ = aux_sym_74 ℚ b') (ρ₂ : B₂.ρ = aux_sym_74 ℚ b₂) {x : B.P r} (hx : x ∈ B.X r) {k : B'.L r} {x'} (o : aux_sym_5787 k x')
    (z : k.1 ≤ auxDef_2836 g r) : ∃ k₂ : B₂.L (r + r), let j := fun z : B'.P r => (aux_sym_2836 x.1 z.1, aux_sym_297 e x.2 z.2)
      aux_sym_5787 k₂ (j x') ∧ aux_sym_179 k₂ (j x') = j '' aux_sym_179 k x' ∧ aux_sym_5355 k₂ (j x') = aux_sym_5355 k x' := by
  obtain ⟨β, hβ⟩ : ∃ β : Matrix (Fin B₂.E.n) (Fin B'.E.n) ℤ, ∀ (R : Type) [CommRing R] w,
      β.map (Int.cast : ℤ → R) *ᵥ w = Λ.map Int.cast *ᵥ aux_sym_5035 e₂ 0 w := ⟨Λ.submatrix id (e₂ ∘ .inr), fun R _ w => funext fun i => by
    simp [mulVec, dotProduct, ← e₂.sum_comp, aux_eq_lem_15578]⟩
  have aux_sym_8738 : aux_sym_8165 B'.E B₂.E (β.map Int.cast) := ⟨fun v w q => by
    rw [eq_of_matrix_lem_420, mulVecLin_apply, mulVecLin_apply, hβ, hβ] at q
    exact ((aux_iff_lem_1301 _ _ _ _).1 (h.inj q)).2, fun v w => by rw [hβ, hβ, hβ, ← h.aux_sym_1028, aux_eq_lem_15649 h.p₂, mulVec_zero]⟩
  have aux_sym_4537 : ∀ z : B'.P r, z.1 ∈ aux_sym_10858 g r → B'.aux_decl_311 z ∈ B'.E.X → B₂.aux_decl_311 (r := r + r) (aux_sym_2836 x.1 z.1, aux_sym_297 e x.2 z.2) ∈ B₂.E.X := fun z u v =>
    (aux_lem_4089 B₂ ((aux_iff_lem_1123 _ _).2 ⟨hx.1, u⟩)).2 ((h.p.2.1 _ _).2 ⟨hx.2, (aux_lem_4089 B' u).1 v⟩)
  have aux_sym_1168 : ∀ w, ad B₂.E.L ℝ (B₂.aux_decl_311 (r := r + r) (aux_sym_2836 x.1 x'.1, aux_sym_297 e x.2 x'.2)) *ᵥ (aux_sym_4062 (β.map Int.cast) *ᵥ w) =
      aux_sym_4062 (β.map Int.cast) *ᵥ (ad B'.E.L ℝ (B'.aux_decl_311 x') *ᵥ w) := fun w => by
    rw [eq_of_matrix_lem_420, hβ, hβ, h.aux_decl_311 l hx.1 o.1.1, ← h.aux_sym_1028, aux_eq_lem_15649 h.p₂, mulVec_zero]
  have m₂ := (aux_iff_lem_1123 _ _).2 ⟨hx.1, o.1.1⟩
  have gb := @aux_eq_lem_13227 g r g r l.aux_sym_8447
  refine ⟨(k.1.map linearMapDef_8, k.2.map (β.map Int.cast).mulVecLin), ⟨⟨m₂, ?_, ?_⟩, aux_sym_8738.aux_sym_9307 aux_sym_1168 (aux_sym_4537 _ o.1.1 o.2.1) o.2⟩,
    Set.Subset.antisymm ?_ ?_, congrArg₂ (· + ·) ((congrArg (aux_sym_2832.aux_sym_5355 · _) (le_antisymm ?_ ?_)).trans (aux_eq_lem_4582 _ _ _))
      ((congrArg (B₂.E.aux_sym_5355 · _) (le_antisymm ?_ ?_)).trans (aux_sym_8738.aux_sym_5355 aux_sym_1168 (aux_sym_4537 _ o.1.1 o.2.1)))⟩
  · rintro _ ⟨A, a, rfl⟩
    exact aux_lem_16164 (z a)
  · rintro _ ⟨A, a, rfl⟩
    refine (complex_eq_lem_299 _).ge ⟨_, o.1.2.2 A a, show aux_sym_5776 0 _ = aux_sym_2832.aux_sym_8744 (aux_sym_2836 _ _) * aux_sym_2832.toC (linearMapDef_8 A) - aux_sym_2832.toC (linearMapDef_8 A) * aux_sym_2832.aux_sym_8744 (aux_sym_2836 _ _) from ?_⟩
    rw [gb _ _ m₂, aux_eq_lem_12157, aux_eq_lem_10236, aux_eq_lem_10236, aux_eq_lem_1984, mul_zero, zero_mul, sub_self]
  · rintro ⟨Z, y⟩ ⟨⟨m, u⟩, v, w⟩
    obtain ⟨Y, a, c⟩ := (complex_eq_lem_299 _).le u
    replace c : aux_sym_2832.aux_sym_8744 Z = aux_sym_5776 (0 + aux_sym_2832.aux_sym_8744 x.1) (Y + aux_sym_2832.aux_sym_8744 x'.1) := by rw [← aux_eq_lem_11550, ← gb _ _ m₂]; exact (eq_sub_iff_add_eq.1 c).symm
    obtain ⟨s, T, rfl⟩ := aux_sym_2832.AuxNs5361.aux_sym_7739 l.aux_sym_8447 m c
    obtain ⟨y, y', rfl⟩ := aux_sym_1815 e y
    obtain ⟨c1, c2⟩ := aux_eq_lem_10105 ((gb _ _ m).symm.trans c)
    obtain ⟨m1, aux_sym_1112⟩ := (aux_iff_lem_1123 _ _).1 m
    obtain rfl : s = x.1 := aux_sym_2832.aux_sym_1764.aux_lem_13777 (l.aux_sym_8447 g r _ m1).1 (l.aux_sym_8447 g r _ hx.1).1 (c1.trans (zero_add _))
    obtain ⟨t, ht, aux_sym_4369⟩ := (aux_lem_7492 _).le w
    rw [eq_of_matrix_lem_420, mulVecLin_apply, hβ, h.aux_decl_311 l hx.1 o.1.1, ← aux_lem_780 y, h.aux_decl_311 l (x := (x.1, y)) (x' := (T, y')) m1 aux_sym_1112, ← mulVec_sub, aux_eq_lem_2964] at aux_sym_4369
    obtain ⟨d1, rfl⟩ := (aux_iff_lem_1301 _ _ _ _).1 (h.inj aux_sym_4369)
    obtain rfl : y = x.2 := ((aux_iff_lem_1301 _ _ _ _).1 (sub_eq_zero.1 d1.symm)).2
    exact ⟨(T, y'), ⟨⟨aux_sym_1112, by rwa [c2, add_sub_cancel_right]⟩, (aux_lem_4089 B' aux_sym_1112).2 ((h.p.2.1 _ _).1 ((aux_lem_4089 B₂ m).1 v)).2, ht⟩, rfl⟩
  · rintro _ ⟨y, ⟨⟨m, u⟩, v, w⟩, rfl⟩
    have m' := (aux_iff_lem_1123 _ _).2 ⟨hx.1, m⟩
    refine ⟨⟨m', (complex_eq_lem_299 _).ge ⟨_, u, show aux_sym_5776 0 _ = aux_sym_2832.aux_sym_8744 (aux_sym_2836 _ _) - aux_sym_2832.aux_sym_8744 (aux_sym_2836 _ _) by rw [gb _ _ m', gb _ _ m₂, aux_eq_lem_1984, sub_self]⟩⟩,
      aux_sym_4537 y m v, (aux_lem_7492 _).ge ⟨_, w, ?_⟩⟩
    rw [eq_of_matrix_lem_420, mulVecLin_apply, hβ, h.aux_decl_311 l hx.1 o.1.1, h.aux_decl_311 l hx.1 m, ← mulVec_sub, aux_eq_lem_2964, sub_self]
  · rintro _ ⟨⟨A, a, rfl⟩, c⟩
    exact ⟨A, ⟨a, (aux_iff_lem_1297 l).2 ⟨o.1.2.1 A a, congrArg Prod.snd (aux_injective_lem_89
      (((aux_lem_9259 0 A).symm.trans ((aux_iff_lem_1297 l).1 c).2).trans (map_zero _).symm))⟩⟩, rfl⟩
  · rintro _ ⟨A, ⟨a, c⟩, rfl⟩
    exact ⟨⟨A, a, rfl⟩, (aux_iff_lem_1297 l).2 ⟨aux_lem_16164 (z a), (aux_lem_9259 0 A).trans
      ((congrArg (fun C => aux_sym_6886 g ℚ (0, C)) ((aux_iff_lem_1297 l).1 c).2).trans (map_zero (aux_sym_6886 g ℚ)))⟩⟩
  all_goals
    have aux_sym_10871 : ∀ (w : aux_sym_3583 B'.E.n ℚ) (A : AuxNs196 (g + r) ℚ), (aux_sym_8626 (linearMapDef_8 A) = B₂.ρ fun i => (β.map Int.cast *ᵥ w) (B₂.e (.inl i))) ↔
        aux_sym_8626 A = B'.ρ fun i => w (B'.e (.inl i)) := fun w A => by
      obtain ⟨a, d, rfl⟩ := aux_sym_1815 B'.e w
      obtain ⟨s, u, v⟩ := h.ex ℚ 0 0 a d
      rw [hβ, ← aux_eq_zero_lem_1992 (e := B.e), u, aux_eq_lem_4363, aux_eq_lem_4363, ρ', ρ₂, v, map_zero, show aux_sym_8626 (linearMapDef_8 A) = _ from aux_lem_9259 0 A, aux_injective_lem_89.eq_iff,
        Prod.mk.injEq]
      exact and_iff_right rfl
  · rintro _ ⟨⟨w, a, rfl⟩, c⟩
    obtain ⟨_, ⟨A, u, rfl⟩, v⟩ := aux_iff_lem_69.1 c
    exact ⟨w, ⟨a, aux_iff_lem_69.2 ⟨A, u, (aux_sym_10871 w A).1 v⟩⟩, rfl⟩
  · rintro _ ⟨w, ⟨a, c⟩, rfl⟩
    obtain ⟨A, u, v⟩ := aux_iff_lem_69.1 c
    exact ⟨⟨w, a, rfl⟩, aux_iff_lem_69.2 ⟨_, ⟨A, u, rfl⟩, (aux_sym_10871 w A).2 v⟩⟩
omit h l

theorem aux_sym_105 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (l1 : finrankDef_40) : aux_sym_7009 := by
  intro g r B B' B₂ e E₂ e₂ p p₂
  obtain ⟨b, -, m⟩ := eq_of_linear_map_lem_29 B.aux_sym_10830
  obtain ⟨b', ρ', m'⟩ := eq_of_linear_map_lem_29 B'.aux_sym_10830
  obtain ⟨b₂, ρ₂, m₂⟩ := eq_of_linear_map_lem_29 B₂.aux_sym_10830
  obtain ⟨Λ, h⟩ := aux_exists_lem_402 p p₂ m m' m₂
  obtain ⟨c, hc⟩ := h.den a.l a.G x y.aux_sym_10448
  refine ⟨fun z hz k z' o => ?_, c, fun G => ⟨_, hc G, fun 𝔥 z z' => and_congr_right fun u => ?_⟩⟩
  · obtain ⟨n, w⟩ := aux_mem_lem_2225 a.l o.1.1
    obtain ⟨o', w', c1, c2⟩ := (((l1 g r B').2 k z').2 o).2.2.2 (auxDef_2836 g r, ⊤) ⟨n, o.2.1, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩
    have s : aux_sym_179 k z' ⊆ aux_sym_179 (auxDef_2836 g r, ⊤) z' := fun t u => ⟨w _ u.1.1, u.2.1, aux_lem_29828⟩
    have := h.aux_sym_62 a.l ρ' ρ₂ hz o' inf_le_right
    rwa [w', Set.inter_eq_left.2 s, c1.antisymm (c2.1 s)] at this
  · obtain ⟨m1, aux_sym_1112⟩ := (aux_iff_lem_1123 _ _).1 u.1
    refine and_congr ((aux_lem_4089 B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (aux_lem_4089 B m1) (aux_lem_4089 B' aux_sym_1112))).symm))
      (and_congr h.aux_sym_8738.aux_sym_60 ?_)
    rw [h.aux_decl_311 a.l m1 aux_sym_1112, ← eq_of_matrix_lem_420]
    exact h.aux_sym_8738.aux_sym_208
end AuxNs1671.T
