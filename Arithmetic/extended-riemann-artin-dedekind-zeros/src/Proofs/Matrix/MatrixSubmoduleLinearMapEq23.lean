module
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Matrix.MatrixSubmoduleRingHom6
public import Proofs.Matrix.MatrixEnnrealEqZero2
import Proofs.Measure.MeasurePolySubmodule2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs5324
open aux_sym_279 AuxStruct26.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem matrix_eq_lem_6 [DecidableEq ι] : aux_sym_9362 ℚ (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrix_eq_zero_lem : aux_sym_9362 ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem eq_of_matrix_lem_2 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 ℚ (s * t) = aux_sym_9362 ℚ s * aux_sym_9362 ℚ t :=
    Matrix.map_mul (f := Int.castRingHom ℚ)

theorem aux_eq_lem_103 (s t : Matrix κ ι ℤ) : aux_sym_9362 ℚ (s - t) = aux_sym_9362 ℚ s - aux_sym_9362 ℚ t :=
    Matrix.map_sub _ Int.cast_sub s t

theorem eq_of_matrix_lem_299 (q : ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 ℚ (q • t) = (q : ℚ) • aux_sym_9362 ℚ t := by
  ext
  simp [aux_sym_9362]

theorem eq_of_matrix_lem_423 (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    aux_sym_9362 ℚ (fromCols t t') = fromCols (aux_sym_9362 ℚ t) (aux_sym_9362 ℚ t') := by ext i (j | j) <;> rfl

theorem eq_of_matrix_lem_553 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    aux_sym_9362 ℚ (fromRows t t') = fromRows (aux_sym_9362 ℚ t) (aux_sym_9362 ℚ t') := by ext (i | i) j <;> rfl

theorem eq_of_matrix_lem_925 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    aux_sym_9362 ℚ (fromBlocks t 0 0 t') = fromBlocks (aux_sym_9362 ℚ t) 0 0 (aux_sym_9362 ℚ t') := by
  ext (i | i) (j | j) <;> simp [aux_sym_9362]

theorem matrix_injective_lem : Function.Injective (aux_sym_9362 ℚ : Matrix κ ι ℤ → _) :=
    Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem lt_of_matrix_lem_8 (t : Matrix κ ι ℚ) : 0 < matrixProdDef_7 t := Finset.prod_pos fun p _ => (t p.1 p.2).den_pos

theorem eq_of_matrix_lem_804 (t : Matrix κ ι ℚ) : aux_sym_9362 ℚ (aux_sym_4669 t) = (matrixProdDef_7 t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ matrixProdDef_7 t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have e : (matrixProdDef_7 t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [aux_sym_4669, aux_sym_9362, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e, Rat.num_intCast]

theorem aux_lem_29426 (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ aux_sym_9362 ℚ u = (q : ℚ) • t :=
    ⟨matrixProdDef_7 t, aux_sym_4669 t, by exact_mod_cast (lt_of_matrix_lem_8 t).ne', by rw [eq_of_matrix_lem_804, Int.cast_natCast]⟩

theorem matrix_ne_zero_lem_2 (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ aux_sym_9362 ℚ u = (q : ℚ) • t ∧ aux_sym_9362 ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, hu⟩ := aux_lem_29426 t
  obtain ⟨q', u', hq', hu'⟩ := aux_lem_29426 t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩ <;>
    simp [eq_of_matrix_lem_299, hu, hu', smul_smul, mul_comm]

private theorem aux_iff_lem_2099 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {x : κ → M.W} :
    x ∈ (⊥ : M.Sub κ).1 ↔ x = 0 :=
  Submodule.mem_bot R

omit [Fintype κ] [Fintype κ'] in
private theorem aux_iff_lem_161 {W : Type} [Zero W] {a : κ → W} {b : κ' → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

private theorem eq_of_matrix_lem_906 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {t t' : Matrix κ ι R}
    (h : aux_sym_47 M.W t = aux_sym_47 M.W t') (X : M.Sub ι) : X.map t = X.map t' :=
  Subtype.ext (by rw [eq_of_matrix_lem_4, eq_of_matrix_lem_4, h])

section Ring
variable {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem aux_eq_lem_1696 (h : X ≤ aux_sym_254 (t - t') ⊥) {x} (hx : x ∈ X.1) : aux_sym_47 M.W t x = aux_sym_47 M.W t' x := by
  exact sub_eq_zero.1 <| (eq_of_matrix_lem_242 t t' x).symm.trans <| aux_iff_lem_2099.1 ((show X.1 ≤ _ from h) hx)

theorem aux_eq_lem_31 (h : X ≤ aux_sym_254 (t - t') ⊥) : X.map t = X.map t' := AuxStruct26.Sub.ext fun y => by
  simp only [aux_sym_206]
  exact exists_congr fun x => and_congr_right fun hx => by rw [aux_eq_lem_1696 h hx]

theorem aux_eq_lem_6030 (h : X ≤ aux_sym_254 (t - t') ⊥) : X ⊓ aux_sym_254 t ⊥ = X ⊓ aux_sym_254 t' ⊥ := AuxStruct26.Sub.ext fun x => by
  simp only [aux_eq_lem_33, Submodule.mem_inf, iff_of_matrix_lem, aux_iff_lem_2099]
  exact and_congr_right fun hx => by rw [aux_eq_lem_1696 h hx]

theorem matrix_lem_72 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.aux_sym_6126 X' ⊓ aux_sym_254 (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ aux_sym_254 t' (X.map t) := AuxStruct26.Sub.ext fun y => by
  simp only [aux_sym_206, aux_eq_lem_33, Submodule.mem_inf, iff_of_matrix_lem, aux_iff_lem_1132, aux_iff_lem_2099, aux_sym_573,
    aux_sym_2933, aux_sym_324, zero_add]
  constructor
  · rintro ⟨z, ⟨⟨hl, hr⟩, h0⟩, rfl⟩
    exact ⟨hr, _, X.1.neg_mem hl, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h0⟩
  · rintro ⟨hy, x, hx, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem hx, hy⟩, ?_⟩, rfl⟩
    show aux_sym_47 M.W t (-x) + aux_sym_47 M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem matrix_lem_32 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.aux_sym_6126 X' ⊓ aux_sym_254 (fromCols t t') ⊥ ⊓ aux_sym_254 (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ aux_sym_254 t ⊥).aux_sym_6126 ⊥ := AuxStruct26.Sub.ext fun z => by
  simp only [aux_eq_lem_33, Submodule.mem_inf, iff_of_matrix_lem, aux_iff_lem_1132, aux_iff_lem_2099, aux_sym_573, aux_sym_2933,
    aux_sym_324, zero_add]
  constructor
  · rintro ⟨⟨⟨hl, -⟩, h0⟩, hr⟩
    exact ⟨⟨hl, by simpa [hr] using h0⟩, hr⟩
  · rintro ⟨⟨hl, h0⟩, hr⟩
    exact ⟨⟨⟨hl, by simp [hr]⟩, by simp [hr, h0]⟩, hr⟩

theorem eq_of_matrix_lem_545 (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.aux_sym_6126 X' ⊓ aux_sym_254 (fromBlocks t 0 0 t') ⊥ = (X ⊓ aux_sym_254 t ⊥).aux_sym_6126 (X' ⊓ aux_sym_254 t' ⊥) := AuxStruct26.Sub.ext fun z => by
  simp only [aux_eq_lem_33, Submodule.mem_inf, iff_of_matrix_lem, aux_iff_lem_1132, aux_iff_lem_2099, aux_sym_5362, aux_sym_2933,
    add_zero, zero_add, aux_iff_lem_161]
  exact and_and_and_comm
end Ring

variable {A : aux_sym_279} {S : A.M.Sub ι}

theorem aux_lem_24248 {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : aux_sym_9362 ℚ u = q • t)
    (S : A.M.Sub ι) : aux_sym_4418 u S = S.map t := by
  show S.map (aux_sym_9362 ℚ u) = _
  rw [h]
  refine le_antisymm (aux_le_lem_6595 q t S) ?_
  simpa [smul_smul, inv_mul_cancel₀ hq] using aux_le_lem_6595 q⁻¹ (q • t) S

theorem aux_lem_578 {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : aux_sym_9362 ℚ u = q • t)
    (S : A.M.Sub ι) : aux_decl_255 u S = S ⊓ aux_sym_254 t ⊥ := by
  show S ⊓ aux_sym_254 (aux_sym_9362 ℚ u) ⊥ = _
  rw [h]
  congr 1
  exact AuxStruct26.Sub.ext fun x => by simp only [iff_of_matrix_lem, aux_iff_lem_2099, aux_eq_lem_12521, smul_eq_zero, hq, false_or]

theorem aux_eq_lem_5628 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux_sym_4418 (s * t) S = aux_sym_4418 s (aux_sym_4418 t S) := by
  show S.map (aux_sym_9362 ℚ (s * t)) = (S.map (aux_sym_9362 ℚ t)).map (aux_sym_9362 ℚ s)
  rw [AuxStruct26.Sub.aux_eq_lem_195, eq_of_matrix_lem_2]

theorem eq_of_matrix_lem_233 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    aux_sym_4418 t (aux_decl_255 (s * t) S) = aux_decl_255 s (aux_sym_4418 t S) := by
  show (S ⊓ aux_sym_254 (aux_sym_9362 ℚ (s * t)) ⊥).map (aux_sym_9362 ℚ t) = S.map (aux_sym_9362 ℚ t) ⊓ aux_sym_254 (aux_sym_9362 ℚ s) ⊥
  rw [eq_of_matrix_lem_2, ← aux_eq_lem_255, eq_of_matrix_lem_378]

theorem of_matrix_lem_255 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux_decl_255 t (aux_decl_255 (s * t) S) = aux_decl_255 t S := by
  have h : aux_sym_254 (aux_sym_9362 ℚ t) (⊥ : A.M.Sub κ) ≤ aux_sym_254 (aux_sym_9362 ℚ (s * t)) ⊥ := by
    rw [eq_of_matrix_lem_2, ← AuxStruct26.Sub.aux_eq_lem_255]
    exact AuxStruct26.Sub.aux_lem_427 _ bot_le
  show S ⊓ aux_sym_254 (aux_sym_9362 ℚ (s * t)) ⊥ ⊓ aux_sym_254 (aux_sym_9362 ℚ t) ⊥ = S ⊓ aux_sym_254 (aux_sym_9362 ℚ t) ⊥
  rw [inf_assoc, inf_eq_right.2 h]

omit [Fintype κ] in
theorem aux_eq_lem_9130 (e : ι ≃ κ) (x : ι → A.M.W) : aux_sym_47 A.M.W (aux_sym_2775 ℚ e) x = fun k => x (e.symm k) := by
  classical
  rw [show aux_sym_2775 ℚ e = aux_sym_10991 ℚ e.symm from
      funext₂ fun _ _ => if_congr e.eq_symm_apply.symm rfl rfl, aux_eq_lem_8387]
  rfl

theorem aux_iff_lem_1709 {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (aux_decl_290 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  show x ∈ (S.map (aux_sym_2775 ℚ e)).1 ↔ _
  simp only [aux_sym_206, aux_eq_lem_9130]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨_, h, by simp⟩⟩

theorem aux_eq_lem_11123 (x : ι ⊕ κ → A.M.W) : aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [aux_sym_9294, aux_sym_9362, aux_sym_2340]

omit [Fintype ι] in
theorem aux_eq_lem_13923 (x : κ → A.M.W) : aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8832 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  funext j
  cases j with
  | inl i => simp [aux_sym_9294, aux_sym_9362, aux_sym_8832]
  | inr j =>
    rw [aux_sym_9294, Finset.sum_eq_single j (fun b _ hb => by
        have : (Sum.inr j : ι ⊕ κ) ≠ .inr b := fun h => hb (Sum.inr_injective h).symm
        simp [aux_sym_9362, aux_sym_8832, this]) fun h => absurd (Finset.mem_univ _) h]
    simp [aux_sym_9362, aux_sym_8832]

omit [Fintype ι] [Fintype κ] in
theorem aux_eq_lem_9147 {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x :=
    Sum.elim_comp_inl_inr x

theorem aux_eq_lem_6760 (X : A.M.Sub (ι ⊕ κ)) : aux_decl_255 (aux_sym_2340 ι κ) X = aux_decl_764 ⊥ (flat X) := AuxStruct26.Sub.ext fun x => by
  show x ∈ (X ⊓ aux_sym_254 (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) ⊥).1 ↔
    x ∈ ((⊥ : A.M.Sub ι).aux_sym_6126 (aux_sym_254 (aux_sym_9362 ℚ (aux_sym_8832 ι κ)) X)).1
  simp only [aux_eq_lem_33, Submodule.mem_inf, iff_of_matrix_lem, aux_iff_lem_1132, aux_iff_lem_2099, aux_eq_lem_11123, aux_eq_lem_13923]
  rw [and_comm]
  exact and_congr_right fun h0 => by rw [← h0, aux_eq_lem_9147]

theorem aux_eq_lem_961 (X : A.M.Sub κ) : aux_sym_4418 (aux_sym_8832 ι κ) X = aux_decl_764 ⊥ X := AuxStruct26.Sub.ext fun y => by
  show y ∈ (X.map (aux_sym_9362 ℚ (aux_sym_8832 ι κ))).1 ↔ y ∈ ((⊥ : A.M.Sub ι).aux_sym_6126 X).1
  simp only [aux_sym_206, aux_eq_lem_13923, aux_iff_lem_1132, aux_iff_lem_2099]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩, fun ⟨h0, hx⟩ => ⟨_, hx, by rw [← h0, aux_eq_lem_9147]⟩⟩

theorem eq_of_matrix_lem_389 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (aux_decl_290 e S).map (t.submatrix f.symm e.symm) = aux_decl_290 f (S.map t) := by
  show (S.map (aux_sym_2775 ℚ e)).map _ = (S.map t).map (aux_sym_2775 ℚ f)
  rw [AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195]
  refine eq_of_matrix_lem_906 (LinearMap.ext fun x => ?_) S
  rw [aux_sym_10662, aux_sym_10662, aux_eq_lem_9130, aux_eq_lem_9130, aux_sym_831]
  funext k
  simp [Function.comp_def]

theorem eq_of_matrix_lem_257 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    aux_decl_290 e S ⊓ aux_sym_254 (t.submatrix f.symm e.symm) ⊥ = aux_decl_290 e (S ⊓ aux_sym_254 t ⊥) := AuxStruct26.Sub.ext fun z => by
  simp only [aux_eq_lem_33, Submodule.mem_inf, aux_iff_lem_1709, iff_of_matrix_lem, aux_iff_lem_2099, aux_sym_831, Equiv.symm_symm,
    Function.comp_def]
  exact and_congr_right fun _ =>
    ⟨fun h => funext fun k => by simpa using congrFun h (f k), fun h => funext fun k => by simp [h]⟩

theorem aux_eq_lem_8528 (e : ι ≃ κ) (S : A.M.Sub ι) : aux_sym_3844.aux_sym_6360 (aux_decl_290 e S) = aux_sym_3844.aux_sym_6360 S := by
  have hk : S ⊓ aux_sym_254 (aux_sym_2775 ℚ e) ⊥ = ⊥ := AuxStruct26.Sub.ext fun x => by
    simp only [aux_eq_lem_33, Submodule.mem_inf, iff_of_matrix_lem, aux_iff_lem_2099, aux_eq_lem_9130]
    exact ⟨fun ⟨_, h⟩ => funext fun i => by simpa using congrFun h (e i),
      fun h => ⟨by simp [h], by rw [h]; rfl⟩⟩
  rw [aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_2775 ℚ e) S, hk, aux_sym_3844.aux_eq_zero_lem_1398, add_zero]

variable (d : AuxNs273 A)

private theorem aux_eq_zero_lem_1089 {U : A.M.Sub Unit} (h : U ∈ A.aux_decl_72)
    (h' : Real.binEntropy (aux_sym_3844.aux_sym_6360 U) = 0) : d.deg U = 0 :=
  le_antisymm (d.nonpos U (aux_lem_27599 h)) (by simpa [h'] using d.step U h)

theorem aux_eq_lem_8166 (e : ι ≃ κ) (hS : A.AuxNs457 S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [show T = aux_decl_290 e S from AuxStruct26.Sub.ext fun x => by rw [h, aux_iff_lem_1709]]
  exact d.reindex e S hS

theorem aux_eq_zero_lem_1715 [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have all : ∀ {κ : Type} [Fintype κ] [IsEmpty κ] (T : A.M.Sub κ) (y : κ → A.M.W), y ∈ T.1 :=
    fun T y => Subsingleton.elim 0 y ▸ T.1.zero_mem
  have hS : S = ⊥ := AuxStruct26.Sub.ext fun x => iff_of_true (all _ _) (all _ _)
  have h := aux_eq_lem_8166 d (Equiv.sumEmpty ι ι) (aux_lem_33532 aux_sym_9692 aux_sym_9692) (T := S) fun x =>
    iff_of_true (all _ _) (all _ _)
  rw [d.aux_sym_6126 _ _ aux_sym_9692 aux_sym_9692, ← hS] at h
  linarith

theorem sum_eq_lem_175 (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.AuxNs457 (S j)) →
    d.deg (aux_decl_151 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option
    (P := fun J [Fintype J] => ∀ S : J → A.M.Sub ι, (∀ j, A.AuxNs457 (S j)) →
      d.deg (aux_decl_151 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro α β _ e ih S hS
    let _ := Fintype.ofEquiv β e.symm
    rw [aux_eq_lem_8166 d ((Equiv.refl ι).prodCongr e) (aux_lem_31152 fun a => hS (e a)) fun x => by
        simp only [aux_sym_46]
        exact ⟨fun h a => h (e a), fun h b => by simpa using h (e.symm b)⟩,
      ih _ fun a => hS (e a)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro S _
    simp [aux_eq_zero_lem_1715]
  · intro α _ ih S hS
    let e : (ι × α) ⊕ ι ≃ ι × Option α :=
      ⟨Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none),
        fun p => p.2.elim (.inr p.1) fun a => .inl (p.1, a),
        by rintro (⟨_, _⟩ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    rw [aux_eq_lem_8166 d e (aux_lem_33532 (aux_lem_31152 fun a => hS (some a)) (hS none)) fun x => by
        simp only [aux_sym_46, aux_iff_lem_1132, Option.forall]
        exact and_comm,
      d.aux_sym_6126 _ _ (aux_lem_31152 fun a => hS (some a)) (hS none), ih _ fun a => hS (some a),
      Fintype.sum_option]
    ring

theorem sum_eq_lem_266 {U : ι → A.M.Sub Unit} (h : ∀ j, A.AuxNs457 (U j)) : d.deg (aux_sym_10033.aux_sym_3244 U) = ∑ j, d.deg (U j) := by
  rw [aux_eq_lem_8166 d (Equiv.punitProd ι) (aux_lem_31152 h) fun x => by rw [aux_sym_10033.aux_iff_lem_857, aux_sym_46]; rfl,
    sum_eq_lem_175 d ι U h]

theorem aux_lem_32774 : d.deg (⊥ : A.M.Sub ι) = 0 := by
  rw [← aux_sym_10033.aux_eq_lem_12432 (J := ι), sum_eq_lem_266 d fun _ => aux_sym_9692]
  exact Finset.sum_eq_zero fun _ _ =>
    aux_eq_zero_lem_1089 d (aux_mem_lem_1256 A) (by rw [aux_sym_3844.aux_eq_zero_lem_1398, Real.binEntropy_zero])

theorem aux_eq_zero_lem_858 : d.deg (⊤ : A.M.Sub ι) = 0 := by
  rw [← aux_sym_10033.aux_eq_lem_13467 (J := ι), sum_eq_lem_266 d fun _ => aux_sym_5968]
  refine Finset.sum_eq_zero fun _ _ => aux_eq_zero_lem_1089 d (aux_mem_lem_1565 A) ?_
  rw [aux_sym_3844.aux_eq_lem_930, A.mass, Fintype.card_unit, Nat.cast_one, one_mul, Real.binEntropy_one]

end AuxNs5324
end aux_sym_4249
