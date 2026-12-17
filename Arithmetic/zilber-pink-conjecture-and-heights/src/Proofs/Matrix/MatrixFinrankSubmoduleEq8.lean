import Proofs.General.AuxDefs62
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Scheme.SchemeMvpolyMatrixMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AuxNs1671.L
open Matrix Module aux_sym_6671 aux_sym_6671.L
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
open aux_sym_2902 (aux_sym_297 aux_sym_3452)
variable {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}

section
variable {α β : Type} {x : aux_sym_3583 D.n α} {x' : aux_sym_3583 D'.n α}
theorem aux_eq_lem_13510 (a) : aux_sym_297 e x x' (e a) = Sum.elim x x' a := by simp only [aux_sym_297, Function.comp_apply, Equiv.symm_apply_apply]
theorem aux_eq_lem_9479 (a) : aux_sym_297 e x x' (e (.inl a)) = x a := aux_eq_lem_13510 _
theorem aux_eq_lem_11551 (a) : aux_sym_297 e x x' (e (.inr a)) = x' a := aux_eq_lem_13510 _
variable (e) in
theorem aux_eq_lem_12433 (u : aux_sym_3583 E.n α) : ∃ x x', u = aux_sym_297 e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), funext fun i => by
    obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [aux_eq_lem_9479, aux_eq_lem_11551]⟩
theorem aux_lem_28665 (f : α → β) : f ∘ aux_sym_297 e x x' = aux_sym_297 e (f ∘ x) (f ∘ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply, aux_eq_lem_9479, aux_eq_lem_11551]
theorem aux_lem_4826 (P : α → Prop) : (∀ i, P (aux_sym_297 e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  e.surjective.forall.trans (by simp only [Sum.forall, aux_eq_lem_9479, aux_eq_lem_11551])
end
section
variable {R : Type} [CommRing R] {x : aux_sym_3583 D.n R} {x' : aux_sym_3583 D'.n R} {A : aux_sym_5046 D.n R} {B : aux_sym_5046 D'.n R}
theorem aux_iff_lem_1433 : aux_sym_297 e x x' = 0 ↔ x = 0 ∧ x' = 0 :=
  funext_iff.trans ((aux_lem_4826 (· = 0)).trans (and_congr funext_iff funext_iff).symm)
theorem aux_eq_lem_5667 (a b) : aux_sym_3452 e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  simp only [aux_sym_3452, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem aux_eq_lem_9546 : aux_sym_3452 e A B *ᵥ aux_sym_297 e x x' = aux_sym_297 e (A *ᵥ x) (B *ᵥ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, aux_eq_lem_9479, aux_eq_lem_11551, aux_eq_lem_5667, Fintype.sum_sum_type] <;> simp
end
end

section
variable {D D' : AuxStruct54} {f : Fin D'.n → Fin D.n} {U U' : aux_sym_5898 D.n} {V : aux_sym_5898 D'.n} {y y' y'' w : aux_sym_3583 D.n ℝ}
def aux_sym_6119 (D D' : AuxStruct54) (f : Fin D'.n → Fin D.n) : Prop :=
  ∀ (R : Type) [CommRing R] (a b : aux_sym_3583 D.n R), (ad D.L R a *ᵥ b) ∘ f = ad D'.L R (a ∘ f) *ᵥ (b ∘ f)
def aux_sym_6869 {n n' : ℕ} (f : Fin n' → Fin n) (V : aux_sym_5898 n') : aux_sym_5898 n := V.comap (LinearMap.funLeft ℚ ℚ f)
theorem aux_iff_lem_2020 : w ∈ aux_sym_4713 (aux_sym_6869 f V) ↔ w ∘ f ∈ aux_sym_4713 V := by
  simp only [aux_lem_33201]; rfl
theorem aux_sym_6119.aux_sym_60 (h : aux_sym_6119 D D' f) (s : D'.Sub V) : D.Sub (aux_sym_6869 f V) := fun a u b v => by
  show (ad D.L ℚ a *ᵥ b) ∘ f ∈ V
  rw [h]; exact s _ u _ v
theorem aux_sym_6119.aux_sym_9307 (h : aux_sym_6119 D D' f) (hy : y ∈ D.X) (s : D'.aux_sym_5787 V (y ∘ f)) : D.aux_sym_5787 (aux_sym_6869 f V) y :=
  ⟨hy, h.aux_sym_60 s.2.1, fun a u => aux_iff_lem_2020.2 (by rw [h]; exact s.2.2 _ u)⟩
theorem aux_sym_6119.pp (h : aux_sym_6119 D D' f) (u : w ∈ D.pp y) : w ∘ f ∈ D'.pp (y ∘ f) := by
  obtain ⟨z, rfl⟩ := u
  exact ⟨z ∘ f, (h ℝ y z).symm⟩
theorem aux_sym_6119.aux_decl_364 (h : aux_sym_6119 D D' f) (hy : y ∘ f ∈ D'.X) : D.aux_decl_364 y ≤ aux_sym_6869 f (D'.aux_decl_364 (y ∘ f)) :=
  sInf_le ⟨h.aux_sym_60 (aux_lem_32166 hy).2.1, aux_iff_lem_2020.2 (aux_lem_32166 hy).2.2⟩
theorem aux_le_lem_9829 (h : ∀ w ∈ aux_sym_4713 U, w ∈ D.pp y → w ∈ aux_sym_4713 U') : D.aux_sym_5355 U y ≤ D.aux_sym_5355 U' y :=
  Nat.div_le_div_right (Submodule.finrank_mono fun w u => ⟨h w u.1 u.2, u.2⟩)
theorem aux_le_lem_2017 (h : U ≤ U') : D.aux_sym_5355 U y ≤ D.aux_sym_5355 U' y := aux_le_lem_9829 fun _ u _ => aux_sym_2070.2 h u
theorem aux_lem_2528 {n : ℕ} : aux_sym_4713 (⊥ : aux_sym_5898 n) = ⊥ := le_bot_iff.1 (aux_lem_31391.2 fun x u => by
  rw [(Submodule.mem_bot _).1 u]; exact funext fun _ => Rat.cast_zero)
theorem aux_eq_zero_lem_1497 : D.aux_sym_5355 ⊥ y = 0 := by rw [AuxStruct54.aux_sym_5355, aux_lem_2528, bot_inf_eq, finrank_bot]
theorem aux_lem_18342 (h : y ∈ D.X) : D.aux_sym_5787 ⊥ y := ⟨h, fun x _ z u => by rw [(Submodule.mem_bot _).1 u, mulVec_zero]; exact zero_mem _,
  fun x u => by rw [(Submodule.mem_bot _).1 (aux_lem_2528.le (aux_sym_7515 u)), mulVec_zero]; exact zero_mem _⟩
theorem aux_eq_zero_lem_206 (h : ∀ w ∈ aux_sym_4713 U, w ∈ D.pp y → w = 0) : D.aux_sym_5355 U y = 0 :=
  Nat.le_zero.1 ((aux_le_lem_9829 fun w u v => by rw [h w u v]; exact zero_mem _).trans aux_eq_zero_lem_1497.le)
theorem aux_mem_lem_2417 (h : D.aux_sym_5787 U y) (h' : D.aux_sym_5787 U' y) (s : U ≤ U') (m : D.aux_sym_5355 U' y ≤ D.aux_sym_5355 U y) (u : w ∈ aux_sym_4713 U') (v : w ∈ D.pp y) : w ∈ aux_sym_4713 U :=
  ((Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (D.pp y) (aux_sym_2070.2 s)) (by rw [finrank_eq_lem_40 h, finrank_eq_lem_40 h']; omega)).ge ⟨u, v⟩).1
theorem aux_subset_lem_45 (h : U ≤ U') : D.aux_sym_179 U y ⊆ D.aux_sym_179 U' y := fun _ u => ⟨u.1, aux_sym_2070.2 h u.2⟩
theorem aux_mem_lem_2422 (h : y ∈ D.X) (u : y' ∈ D.aux_sym_179 U y) : y ∈ D.aux_sym_179 U y' := ⟨h, by simpa using neg_mem u.2⟩

theorem aux_lem_6584 (x : AuxStruct44) (h : D.aux_sym_5787 U y) (u : y' ∈ D.aux_sym_179 U y) :
    D.sd y' + D.aux_sym_5355 (U ⊓ D.aux_decl_364 y) y = D.sd y + D.aux_sym_5355 (U ⊓ D.aux_decl_364 y') y' := by
  obtain ⟨h', m⟩ := (x.aux_sym_5791 D U y h).1 y' u
  have k : ∀ z, D.aux_sym_5787 U z → D.aux_sym_7570 (U ⊔ D.aux_decl_364 z) z ∧ D.aux_sym_5355 (U ⊔ D.aux_decl_364 z) z + D.aux_sym_5355 (U ⊓ D.aux_decl_364 z) z = D.sd z + D.aux_sym_5355 U z := fun z hz => by
    obtain ⟨a, b⟩ := (x.aux_sym_9088 D U z).2 hz
    refine ⟨a, ?_⟩
    rw [← b, ← (x.aux_sym_10256 D _ z (aux_lem_24833 hz (aux_lem_4423 (aux_lem_32166 hz.1)))).2.2.2.2.2.2.1, AuxStruct54.slice, aux_eq_lem_4102, inf_inf_distrib_right]
    rfl
  have s : ∀ z z', D.aux_sym_5787 U z → z' ∈ D.aux_sym_179 U z → U ⊔ D.aux_decl_364 z' ≤ U ⊔ D.aux_decl_364 z := fun z z' a b => sup_le le_sup_left
    (sInf_le ⟨(k z a).1.2.1, by simpa using add_mem (aux_sym_2070.2 le_sup_left b.2) (k z a).1.2.2⟩)
  have e := le_antisymm (s _ _ h u) (s _ _ h' (aux_mem_lem_2422 h.1 u))
  have e' := ((x.aux_sym_5791 D _ y (aux_lem_4423 (k y h).1)).1 y' (aux_subset_lem_45 le_sup_left u)).2
  have aux_sym_5336 := (k y h).2
  have aux_sym_5555 := (k y' h').2
  rw [e] at aux_sym_5555
  omega
theorem linear_map_eq_zero_lem_4 {t} (h : y ∈ D.X) (p : aux_sym_2902.AuxNs2409 D U t y) : D.aux_sym_7570 (LinearMap.ker (ad D.L ℚ (aux_sym_7755 t)).mulVecLin) y ∧
    D.aux_sym_5355 (U ⊓ LinearMap.ker (ad D.L ℚ (aux_sym_7755 t)).mulVecLin) y = 0 := by
  refine ⟨⟨h, fun a u b v => ?_, aux_lem_33201.2 fun φ => ?_⟩, aux_eq_zero_lem_206 fun w u v => ?_⟩
  · have u' : ad D.L ℚ (aux_sym_7755 t) *ᵥ a = 0 := u
    have v' : ad D.L ℚ (aux_sym_7755 t) *ᵥ b = 0 := v
    have := congrArg (· *ᵥ b) (aux_eq_lem_5927 (L := D.L) (aux_sym_7755 t) a)
    simp only [u', aux_eq_zero_lem_1359, zero_mulVec, sub_mulVec, ← mulVec_mulVec, v', mulVec_zero, sub_zero] at this
    exact this.symm
  · show ad D.L ℚ (aux_sym_7755 t) *ᵥ _ = 0
    rw [aux_eq_lem_10312, ← aux_eq_lem_3564, show ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 from p.2 _ p.1 (aux_sym_6513 _), neg_eq_zero]
    exact funext fun _ => φ.map_zero
  · have : ad D.L ℝ y *ᵥ w = 0 := aux_sym_10238 (W := ⊥) (U := U ⊓ _) (fun a s => p.2 a s.1 (by rw [aux_eq_lem_10312, neg_eq_zero]; exact s.2)) w u
    rw [← neg_eq_zero, ← aux_eq_lem_12914 h v, this, mulVec_zero]
theorem aux_eq_zero_lem_761 {t} (h : y ∈ D.X) (p : aux_sym_2902.AuxNs2409 D U t y) : D.aux_sym_5355 (U ⊓ D.aux_decl_364 y) y = 0 :=
  Nat.le_zero.1 ((aux_le_lem_2017 (inf_le_inf_left _ (sInf_le (linear_map_eq_zero_lem_4 h p).1.2))).trans (linear_map_eq_zero_lem_4 h p).2.le)
theorem aux_eq_lem_6347 (x : AuxStruct44) {t} (h : D.aux_sym_5787 U y) (u : y' ∈ D.aux_sym_179 U y) (p : aux_sym_2902.AuxNs2409 D U t y) (p' : aux_sym_2902.AuxNs2409 D U t y') : y' = y := by
  obtain ⟨a, m⟩ := linear_map_eq_zero_lem_4 h.1 p
  have := ((x.aux_sym_5791 D ⊥ y (aux_lem_18342 h.1)).2.1 _ (aux_lem_24833 h (aux_lem_4423 a)) (aux_subset_lem_45 bot_le)).2 (m.trans aux_eq_zero_lem_1497.symm).le
  exact sub_eq_zero.1 (aux_lem_2528.le (this.ge ⟨u.1, aux_eq_lem_7561.ge ⟨u.2, sub_mem (linear_map_eq_zero_lem_4 u.1 p').1.2.2 a.2.2⟩⟩).2)
theorem aux_eq_lem_6027 {s : Fin D.n → Fin D'.n} (h : aux_sym_6119 D D' f) (h' : aux_sym_6119 D' D s) (e : ∀ i, f (s i) = i) (hy : y ∈ D.X) (hy' : y ∘ f ∈ D'.X) :
    D'.aux_sym_5355 (V ⊓ D'.aux_decl_364 (y ∘ f)) (y ∘ f) = D.aux_sym_5355 (aux_sym_6869 f V ⊓ D.aux_decl_364 y) y := by
  have c : ∀ {R : Type} (a : aux_sym_3583 D.n R), (a ∘ f) ∘ s = a := fun a => funext fun i => congrArg a (e i)
  have m : D'.aux_decl_364 (y ∘ f) ≤ LinearMap.eqLocus (LinearMap.funLeft ℚ ℚ (s ∘ f)) LinearMap.id := sInf_le ⟨fun a u b v => by
    have u' : (a ∘ s) ∘ f = a := u
    have v' : (b ∘ s) ∘ f = b := v
    show ((ad D'.L ℚ a *ᵥ b) ∘ s) ∘ f = ad D'.L ℚ a *ᵥ b
    rw [h', h, u', v'], aux_lem_33201.2 fun φ => congrArg (· ∘ f) (c (φ ∘ y))⟩
  have m' : aux_sym_4713 (D'.aux_decl_364 (y ∘ f)) ≤ LinearMap.eqLocus (LinearMap.funLeft ℝ ℝ (s ∘ f)) LinearMap.id :=
    aux_lem_31391.2 fun a u => congrArg aux_sym_8218 (m u)
  have k : (aux_sym_4713 (aux_sym_6869 f V ⊓ D.aux_decl_364 y) ⊓ D.pp y).map (LinearMap.funLeft ℝ ℝ f) = aux_sym_4713 (V ⊓ D'.aux_decl_364 (y ∘ f)) ⊓ D'.pp (y ∘ f) := by
    rw [aux_eq_lem_7561, aux_eq_lem_7561]
    refine le_antisymm ?_ fun w ⟨⟨u, v⟩, p⟩ => ?_
    · rintro _ ⟨w, ⟨⟨u, v⟩, p⟩, rfl⟩
      exact ⟨⟨(aux_iff_lem_2020 (f := f)).1 u, (aux_iff_lem_2020 (f := f)).1 (aux_sym_2070.2 (h.aux_decl_364 hy') v)⟩, h.pp p⟩
    · have q : (w ∘ s) ∘ f = w := m' v
      have v' := aux_iff_lem_2020.1 (aux_sym_2070.2 (h'.aux_decl_364 (by rwa [c])) v)
      have p' := h'.pp p
      rw [c] at v' p'
      exact ⟨w ∘ s, ⟨⟨aux_iff_lem_2020.2 (by rwa [q]), v'⟩, p'⟩, q⟩
  rw [AuxStruct54.aux_sym_5355, AuxStruct54.aux_sym_5355, ← k, ← (Submodule.equivMapOfInjective _ (fun a b u => by
    rw [← c a, ← c b]; exact congrArg (· ∘ s) u) _).finrank_eq]
variable {E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem aux_sym_6641 {R : Type} (a : aux_sym_3583 D.n R) (b : aux_sym_3583 D'.n R) : aux_sym_2902.aux_sym_297 e a b ∘ (e ∘ .inl) = a := funext aux_eq_lem_9479
theorem aux_sym_4129 {R : Type} (a : aux_sym_3583 D.n R) (b : aux_sym_3583 D'.n R) : aux_sym_2902.aux_sym_297 e a b ∘ (e ∘ .inr) = b := funext aux_eq_lem_11551
theorem aux_sym_6636 (h : aux_sym_2902.auxDef_688 e) : aux_sym_6119 E D (e ∘ .inl) := fun R _ a b => by
  obtain ⟨a, a', rfl⟩ := aux_eq_lem_12433 e a
  obtain ⟨b, b', rfl⟩ := aux_eq_lem_12433 e b
  rw [h.1, aux_eq_lem_9546, aux_sym_6641, aux_sym_6641, aux_sym_6641]
theorem aux_lem_3101 (h : aux_sym_2902.auxDef_688 e) : aux_sym_6119 E D' (e ∘ .inr) := fun R _ a b => by
  obtain ⟨a, a', rfl⟩ := aux_eq_lem_12433 e a
  obtain ⟨b, b', rfl⟩ := aux_eq_lem_12433 e b
  rw [h.1, aux_eq_lem_9546, aux_sym_4129, aux_sym_4129, aux_sym_4129]
theorem aux_lem_8017 {f : Fin D.n → Fin D'.n} (h : aux_sym_2902.auxDef_688 e) (h' : aux_sym_6119 D' D f) : aux_sym_6119 D' E (aux_sym_2902.aux_sym_297 e f id) := fun R _ a b => by
  rw [aux_lem_28665, aux_lem_28665, aux_lem_28665, h.1, aux_eq_lem_9546, h']; rfl
theorem aux_lem_20070 {w : aux_sym_3583 E.n ℝ} (a : w ∘ (e ∘ .inl) = 0) (b : w ∘ (e ∘ .inr) = 0) : w = 0 := by
  obtain ⟨u, v, rfl⟩ := aux_eq_lem_12433 e w
  exact aux_iff_lem_1433.2 ⟨(aux_sym_6641 u v).symm.trans a, (aux_sym_4129 u v).symm.trans b⟩
end
theorem aux_sym_5442 {n a b : ℕ} {W : Submodule ℝ (aux_sym_3583 n ℝ)} {W₁ : Submodule ℝ (aux_sym_3583 a ℝ)} {W₂ : Submodule ℝ (aux_sym_3583 b ℝ)} (f₁ : aux_sym_3583 n ℝ →ₗ[ℝ] aux_sym_3583 a ℝ)
    (f₂ : aux_sym_3583 n ℝ →ₗ[ℝ] aux_sym_3583 b ℝ) (h : ∀ w ∈ W, f₁ w ∈ W₁) (h' : ∀ w ∈ W, f₁ w = 0 → f₂ w ∈ W₂ ∧ (f₂ w = 0 → w = 0)) :
    finrank ℝ W ≤ finrank ℝ W₁ + finrank ℝ W₂ := by
  rw [← (f₁.restrict h).finrank_range_add_finrank_ker]
  refine add_le_add (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective (f := (f₂ ∘ₗ W.subtype ∘ₗ
    (LinearMap.ker (f₁.restrict h)).subtype).codRestrict W₂ fun w => (h' _ w.1.2 (congrArg Subtype.val w.2)).1) ?_)
  exact (injective_iff_map_eq_zero _).2 fun w u => Subtype.ext (Subtype.ext
    ((h' _ w.1.2 (congrArg Subtype.val w.2)).2 (congrArg Subtype.val u)))

section
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_2941 auxDef_7669 aux_sym_8668 aux_sym_5808 complexDef_601)
open aux_sym_2832 (auxDef_2505 aux_sym_8626 aux_sym_241 aux_decl_421 aux_decl_233 aux_decl_287 aux_sym_237 aux_sym_358 aux_sym_10858 aux_decl_215 aux_sym_4028 aux_sym_9323 aux_sym_9204)
variable {g r : ℕ} {A A' : AuxNs196 (g + r) ℚ} {𝔩 𝔨 : aux_sym_9078.Lie (g + r)} {𝔥 : aux_sym_9078.Lie g} {T T' : aux_sym_3628 (g + r)} {𝔲 h_step_2034 : aux_sym_2832.Sub r}
def aux_sym_6 (g r : ℕ) : aux_sym_9078.Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | auxDef_2505 A ∧ aux_sym_8626 A = 0}
def aux_sym_7269 (r : ℕ) (𝔥 : aux_sym_9078.Lie g) : aux_sym_9078.Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | auxDef_2505 A ∧ aux_sym_8626 A ∈ 𝔥}
def aux_sym_68 (𝔩 : aux_sym_9078.Lie (g + r)) : aux_sym_9078.Lie g := LieSubalgebra.lieSpan ℚ _ (aux_sym_8626 '' (𝔩 : Set (AuxNs196 (g + r) ℚ)))
theorem aux_le_lem_9372 (h : 𝔩 ≤ 𝔨) : aux_sym_68 𝔩 ≤ aux_sym_68 𝔨 := LieSubalgebra.lieSpan_mono (Set.image_mono h)
theorem aux_eq_lem_6371 : aux_sym_6 g r = aux_sym_7269 r ⊥ := by simp only [aux_sym_6, aux_sym_7269, LieSubalgebra.mem_bot]
theorem aux_eq_zero_lem_2057 (τ : aux_sym_3628 g) : aux_sym_9078.aux_sym_5355 ⊥ τ = 0 := by
  have : aux_sym_9078.aux_sym_4713 (⊥ : aux_sym_9078.Lie g) = ⊥ := Submodule.span_eq_bot.2 (by
    rintro _ ⟨A, u, rfl⟩
    rw [(LieSubalgebra.mem_bot _).1 u]; exact Matrix.map_zero _ Rat.cast_zero)
  rw [aux_sym_9078.aux_sym_5355, this, bot_inf_eq, finrank_bot]
variable (a : AuxStruct182)
include a
theorem aux_iff_lem_698 : auxDef_2505 A ↔ ∃ c b v S, aux_sym_2941 b ∧ S.IsSymm ∧ A = aux_sym_241 c b v S :=
  ⟨fun ⟨u, c, v⟩ => ⟨-c, ((a.l.aux_sym_1008 g r).2.1 ℚ A (-c)).1 ⟨u, by simpa using v⟩⟩, fun ⟨c, u⟩ =>
    let k := ((a.l.aux_sym_1008 g r).2.1 ℚ A c).2 u; ⟨k.1, -c, k.2⟩⟩
theorem aux_eq_lem_15271 (c : ℚ) b (v : aux_sym_2832.aux_sym_8656 g r ℚ) S : aux_sym_8626 (aux_sym_241 c b v S) = b := ((a.l.aux_sym_1008 g r).1 ℚ c c c b b v v S S).2.2.1
theorem aux_lem_24740 (h : auxDef_2505 A) : aux_sym_2941 (aux_sym_8626 A) := by
  obtain ⟨c, b, v, S, u, -, rfl⟩ := (aux_iff_lem_698 a).1 h
  rwa [aux_eq_lem_15271 a]
theorem aux_sym_3503 (h : auxDef_2505 A) (h' : auxDef_2505 A') : aux_sym_8626 ⁅A, A'⁆ = ⁅aux_sym_8626 A, aux_sym_8626 A'⁆ := by
  obtain ⟨c, b, v, S, u, -, rfl⟩ := (aux_iff_lem_698 a).1 h
  obtain ⟨c', b', v', S', u', -, rfl⟩ := (aux_iff_lem_698 a).1 h'
  rw [Ring.lie_def, ((a.l.aux_sym_1008 g r).1 ℚ c c' c b b' v v' S S').2.2.2.2 u u', aux_eq_lem_15271 a, aux_eq_lem_15271 a, aux_eq_lem_15271 a, Ring.lie_def]
theorem aux_sym_6034 : A ∈ aux_sym_7269 r 𝔥 ↔ auxDef_2505 A ∧ aux_sym_8626 A ∈ 𝔥 := by
  obtain ⟨𝔭, p, -⟩ := (a.l.fld_1691 g r).2.1
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  simp only [aux_sym_7269, ← p] at h ⊢
  exact (LieSubalgebra.lieSpan_le (K := ⟨⟨⟨⟨{A | A ∈ 𝔭 ∧ aux_sym_8626 A ∈ 𝔥}, fun u v => ⟨add_mem u.1 v.1, add_mem u.2 v.2⟩⟩,
    zero_mem _, zero_mem 𝔥⟩, fun c _ u => ⟨𝔭.smul_mem c u.1, 𝔥.smul_mem c u.2⟩⟩, fun u v => ⟨𝔭.lie_mem u.1 v.1, by
      rw [aux_sym_3503 a ((p _).1 u.1) ((p _).1 v.1)]; exact 𝔥.lie_mem u.2 v.2⟩⟩)).2 subset_rfl h
theorem aux_iff_lem_347 : A ∈ aux_sym_6 g r ↔ auxDef_2505 A ∧ aux_sym_8626 A = 0 := by rw [aux_eq_lem_6371, aux_sym_6034 a, LieSubalgebra.mem_bot]
theorem aux_iff_lem_1789 (p : ∀ A ∈ 𝔩, auxDef_2505 A) {b} : b ∈ aux_sym_68 𝔩 ↔ ∃ A ∈ 𝔩, aux_sym_8626 A = b := by
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  exact (LieSubalgebra.lieSpan_le (K := ⟨⟨⟨⟨aux_sym_8626 '' (𝔩 : Set (AuxNs196 (g + r) ℚ)), by
    rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩; exact ⟨A + B, add_mem u v, rfl⟩⟩, 0, zero_mem _, rfl⟩, by
    rintro c _ ⟨A, u, rfl⟩; exact ⟨c • A, 𝔩.smul_mem c u, rfl⟩⟩, by
    rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩; exact ⟨⁅A, B⁆, 𝔩.lie_mem u v, aux_sym_3503 a (p _ u) (p _ v)⟩⟩)).2 subset_rfl h
theorem aux_lem_19076 (p : ∀ A ∈ 𝔩, auxDef_2505 A) : auxDef_7669 (aux_sym_68 𝔩) := fun b h => by
  obtain ⟨A, u, rfl⟩ := (aux_iff_lem_1789 a p).1 h
  exact aux_lem_24740 a (p A u)
theorem aux_le_lem_8325 : aux_sym_6 g r ≤ aux_sym_7269 r 𝔥 := fun _ h => (aux_sym_6034 a).2 ⟨((aux_iff_lem_347 a).1 h).1, ((aux_iff_lem_347 a).1 h).2 ▸ zero_mem _⟩
theorem aux_le_lem_9272 (p : ∀ A ∈ 𝔩, auxDef_2505 A) : 𝔩 ≤ aux_sym_7269 r (aux_sym_68 𝔩) := fun A h => (aux_sym_6034 a).2 ⟨p A h, (aux_iff_lem_1789 a p).2 ⟨A, h, rfl⟩⟩
theorem aux_eq_lem_3888 (p : ∀ A ∈ 𝔩, auxDef_2505 A) : aux_sym_6 g r ⊔ 𝔩 = aux_sym_7269 r (aux_sym_68 𝔩) := le_antisymm (sup_le (aux_le_lem_8325 a) (aux_le_lem_9272 a p)) fun A h => by
  obtain ⟨B, u, e⟩ := (aux_iff_lem_1789 a p).1 ((aux_sym_6034 a).1 h).2
  rw [← sub_add_cancel A B]
  exact add_mem (le_sup_left (α := aux_sym_9078.Lie (g + r)) ((aux_iff_lem_347 a).2 ⟨((aux_sym_6034 a).1 (sub_mem h (aux_le_lem_9272 a p u))).1, sub_eq_zero.2 e.symm⟩))
    (le_sup_right (α := aux_sym_9078.Lie (g + r)) u)
theorem aux_mem_lem_2218 (h : auxDef_2505 A) : A ∈ (aux_sym_6 g r).normalizer := (LieSubalgebra.mem_normalizer_iff _ _).2 fun B u => by
  obtain ⟨u, v⟩ := (aux_iff_lem_347 a).1 u
  refine (aux_iff_lem_347 a).2 ⟨((aux_sym_6034 a (𝔥 := ⊤)).1 (LieSubalgebra.lie_mem _ ((aux_sym_6034 a).2 ⟨h, trivial⟩) ((aux_sym_6034 a).2 ⟨u, trivial⟩))).1, ?_⟩
  rw [aux_sym_3503 a h u, v, lie_zero]
theorem aux_lem_6245 (h : T ∈ aux_sym_10858 g r) : aux_sym_2832.aux_sym_5787 (aux_sym_6 g r) T :=
  let k := (a.l.fld_1691 g r).2.2 T h
  (k.2.2.2.1 _ fun _ u => ((aux_iff_lem_347 a).1 u).1).2 fun A u => aux_mem_lem_2218 a (k.1.2.1 A u)
theorem aux_mem_lem_569 : aux_sym_237 g r ∈ aux_sym_6 g r :=
  (aux_iff_lem_347 a).2 ⟨(aux_iff_lem_698 a).2 ⟨1, 0, 0, 0, by simp [aux_sym_2941], isSymm_zero, rfl⟩, aux_eq_lem_15271 a _ _ _ _⟩
theorem aux_sym_10698 (p : ∀ A ∈ 𝔩, auxDef_2505 A) : aux_decl_233 (𝔩 ⊓ aux_sym_6 g r) = aux_decl_233 𝔩 ∧ aux_decl_287 (𝔩 ⊓ aux_sym_6 g r) = aux_decl_287 𝔩 := by
  have : ∀ v S, aux_sym_241 0 0 v S ∈ 𝔩 ⊓ aux_sym_6 g r ↔ aux_sym_241 0 0 v S ∈ 𝔩 := fun v S => ⟨fun u => u.1, fun u => ⟨u, (aux_iff_lem_347 a).2 ⟨p _ u, aux_eq_lem_15271 a _ _ _ _⟩⟩⟩
  simp only [aux_decl_233, aux_decl_287, this, and_self]
theorem aux_le_lem_8588 : aux_decl_421 𝔩 ≤ aux_sym_68 𝔩 := LieSubalgebra.lieSpan_mono fun _ u => ⟨_, u, aux_eq_lem_15271 a _ _ _ _⟩
theorem aux_le_lem_7343 : aux_sym_68 (aux_sym_7269 r 𝔥) ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨A, u, rfl⟩; exact ((aux_sym_6034 a).1 u).2)
theorem aux_eq_lem_9462 (h : auxDef_7669 𝔥) : aux_decl_421 (aux_sym_7269 r 𝔥) = 𝔥 := le_antisymm ((aux_le_lem_8588 a).trans (aux_le_lem_7343 a)) fun b u => LieSubalgebra.subset_lieSpan
  ((aux_sym_6034 a).2 ⟨(aux_iff_lem_698 a).2 ⟨0, b, 0, 0, h b u, isSymm_zero, rfl⟩, by rwa [aux_eq_lem_15271 a]⟩)
theorem aux_lem_30043 (h : aux_sym_2832.aux_sym_5787 𝔩 T) (h' : aux_sym_2832.aux_sym_5787 𝔨 T) : aux_sym_2832.aux_sym_5787 (𝔩 ⊓ 𝔨) T := ((a.l.fld_256 g r 𝔩 T h).2.2.2.1 𝔨 h').1
theorem aux_eq_lem_3487 (h : aux_sym_2832.aux_sym_5787 𝔩 T) (w : aux_sym_237 g r ∈ 𝔩.normalizer) :
    aux_sym_9078.aux_sym_5787 (aux_decl_421 𝔩) (aux_sym_358 T) ∧ aux_sym_2832.aux_sym_5355 𝔩 T = aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_6 g r) T + aux_sym_9078.aux_sym_5355 (aux_decl_421 𝔩) (aux_sym_358 T) := by
  obtain ⟨-, aux_sym_5336, aux_sym_5555, -⟩ := a.l.fld_2166 g r T h.1
  obtain ⟨t, -, -, k⟩ := aux_sym_5555 𝔩 h.2.1 w
  have n := aux_lem_30043 a h (aux_lem_6245 a h.1)
  have e := ((aux_sym_5555 _ n.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun B u =>
    ⟨(LieSubalgebra.mem_normalizer_iff _ _).1 w B u.1, LieSubalgebra.lie_mem _ (aux_mem_lem_569 a) u.2⟩)).2.2.2 n).2.2
  have z : aux_decl_421 (𝔩 ⊓ aux_sym_6 g r) = ⊥ := le_bot_iff.1 ((aux_le_lem_8588 a).trans ((aux_le_lem_9372 (inf_le_right.trans (aux_le_lem_8325 a))).trans (aux_le_lem_7343 a)))
  rw [z, aux_eq_zero_lem_2057, (aux_sym_10698 a h.2.1).1, (aux_sym_10698 a h.2.1).2] at e
  have := (k h).2.2
  exact ⟨((aux_sym_5336 _ _ _ t).2.1 (k h).1).1, by omega⟩
theorem aux_iff_lem_356 (s : auxDef_7669 𝔥) (h : T ∈ aux_sym_10858 g r) : (aux_sym_2832.aux_sym_7570 (aux_sym_7269 r 𝔥) T ↔ aux_sym_9078.aux_sym_7570 𝔥 (aux_sym_358 T)) ∧
    (aux_sym_2832.aux_sym_5787 (aux_sym_7269 r 𝔥) T → ∀ T' ∈ aux_sym_10858 g r, T' ∈ aux_sym_2832.aux_sym_179 (aux_sym_7269 r 𝔥) T ↔ aux_sym_358 T' ∈ aux_sym_9078.aux_sym_179 𝔥 (aux_sym_358 T)) := by
  have q : ∀ 𝔩 : aux_sym_9078.Lie (g + r), (∀ A ∈ 𝔩, auxDef_2505 A) → aux_sym_6 g r ≤ 𝔩 → ∀ T ∈ aux_sym_10858 g r,
      (aux_sym_2832.aux_sym_7570 𝔩 T ↔ aux_sym_9078.aux_sym_7570 (aux_decl_421 𝔩) (aux_sym_358 T) ∧ aux_sym_4028 T ∈ aux_sym_9204 ℝ (aux_decl_233 (aux_sym_6 g r)) ∧ aux_sym_9323 T ∈ aux_sym_9204 ℂ (aux_decl_287 (aux_sym_6 g r))) ∧ (aux_sym_2832.aux_sym_5787 𝔩 T → aux_sym_2832.aux_sym_179 𝔩 T =
        {T' ∈ aux_sym_10858 g r | aux_sym_358 T' ∈ aux_sym_9078.aux_sym_179 (aux_decl_421 𝔩) (aux_sym_358 T) ∧ aux_sym_4028 T' - aux_sym_4028 T ∈ aux_sym_9204 ℝ (aux_decl_233 (aux_sym_6 g r)) ∧ aux_sym_9323 T' - aux_sym_9323 T ∈ aux_sym_9204 ℂ (aux_decl_287 (aux_sym_6 g r))}) := by
    intro 𝔩 p s T h
    obtain ⟨-, aux_sym_5336, aux_sym_5555, -⟩ := a.l.fld_2166 g r T h
    obtain ⟨t, -, e, k⟩ := aux_sym_5555 𝔩 p (𝔩.le_normalizer (s (aux_mem_lem_569 a)))
    rw [← inf_eq_right.2 s, (aux_sym_10698 a p).1, (aux_sym_10698 a p).2, ← (aux_sym_5336 _ _ _ t).1, ← e (s (aux_mem_lem_569 a))]
    exact ⟨Iff.rfl, fun n => (k n).2.1⟩
  obtain ⟨𝔭, p, v⟩ := (a.l.fld_1691 g r).2.1
  have v' := fun T h => ((q 𝔭 (fun A => (p A).1) (fun A u => (p A).2 ((aux_iff_lem_347 a).1 u).1) T h).1.1 (v T h).1).2
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := q (aux_sym_7269 r 𝔥) (fun A u => ((aux_sym_6034 a).1 u).1) (aux_le_lem_8325 a) T h
  rw [aux_eq_lem_9462 a s] at aux_sym_1323 aux_sym_1492
  refine ⟨aux_sym_1323.trans (and_iff_left (v' T h)), fun n T' h' => ?_⟩
  rw [aux_sym_1492 n]
  exact ⟨fun u => u.2.1, fun u => ⟨h', u, sub_mem (v' T' h').1 (v' T h).1, sub_mem (v' T' h').2 (v' T h).2⟩⟩
theorem aux_mem_lem_797 (h : T ∈ aux_sym_10858 g r) (h' : T' ∈ aux_sym_10858 g r) (e : aux_sym_358 T' = aux_sym_358 T) : T' ∈ aux_sym_2832.aux_sym_179 (aux_sym_6 g r) T := by
  have n := aux_lem_6245 a h
  rw [aux_eq_lem_6371] at n ⊢
  exact ((aux_iff_lem_356 a (fun b u => by simp [(LieSubalgebra.mem_bot _).1 u, aux_sym_2941]) h).2 n T' h').2 ⟨h'.2, by simp [e]⟩
theorem aux_lem_13849 (h : aux_sym_2832.aux_sym_5787 𝔩 T) : aux_sym_9078.aux_sym_5787 (aux_sym_68 𝔩) (aux_sym_358 T) ∧ aux_sym_2832.aux_sym_5355 𝔩 T = aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_6 g r) T + aux_sym_9078.aux_sym_5355 (aux_sym_68 𝔩) (aux_sym_358 T) ∧
    ∀ T' ∈ aux_sym_2832.aux_sym_179 𝔩 T, aux_sym_358 T' ∈ aux_sym_9078.aux_sym_179 (aux_sym_68 𝔩) (aux_sym_358 T) := by
  have s := aux_lem_19076 a h.2.1
  obtain ⟨n, e⟩ := ((a.l.fld_256 g r _ T (aux_lem_6245 a h.1)).2.2.2.1 𝔩 h).2.2.2.2 fun A u => aux_mem_lem_2218 a (h.2.1 A u)
  rw [aux_eq_lem_3888 a h.2.1] at n e
  obtain ⟨n', e'⟩ := aux_eq_lem_3487 a n (LieSubalgebra.le_normalizer _ (aux_le_lem_8325 a (aux_mem_lem_569 a)))
  rw [aux_eq_lem_9462 a s] at n' e'
  rw [inf_eq_right.2 (aux_le_lem_8325 a)] at e'
  rw [inf_comm] at e
  exact ⟨n', by omega, fun T' u => ((aux_iff_lem_356 a s h.1).2 n T' u.1).1 (aux_sym_2832.aux_subset_lem_45 (aux_le_lem_9272 a h.2.1) T u)⟩
theorem aux_le_lem_1375 (p : ∀ A ∈ aux_decl_215 g 𝔲, auxDef_2505 A) : aux_decl_215 g 𝔲 ≤ aux_sym_6 g r ∧ aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲 := by
  have k := (a.l.aux_sym_1008 g r).2.2.1 𝔲
  refine ⟨fun A u => (aux_iff_lem_347 a).2 ⟨p A u, ?_⟩, fun S u => ?_⟩
  · obtain ⟨S, -, rfl⟩ := (k A).1 u
    exact aux_eq_lem_15271 a _ _ _ _
  · obtain ⟨c, b, v, S', -, s, e⟩ := (aux_iff_lem_698 a).1 (p _ ((k _).2 ⟨S, u, rfl⟩))
    rwa [(((a.l.aux_sym_1008 g r).1 ℚ _ _ c _ _ _ _ _ _).2.1.1 e).2.2.2]
theorem aux_eq_lem_13116 (s : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) (h : T ∈ aux_sym_10858 g r) : aux_sym_68 (aux_sym_2832.aux_sym_2974 𝔲 T) = aux_sym_9078.aux_decl_364 (aux_sym_358 T) := by
  obtain ⟨-, k, -, -, -, k'⟩ := (a.l.fld_1691 g r).2.2 T h
  obtain ⟨m, n, -⟩ := k' 𝔲 s
  obtain ⟨l, l'⟩ := (a.G.f.fld_1852 g).2.2.2.2 (aux_sym_358 T) h.2
  exact le_antisymm ((aux_le_lem_9372 (sup_le (k _ ((aux_iff_lem_356 a l.2.1 h).1.2 l).2.2) ((aux_le_lem_1375 a n.2.1).1.trans (aux_le_lem_8325 a)))).trans (aux_le_lem_7343 a))
    (l' _ ((aux_iff_lem_356 a (aux_lem_19076 a m.2.1) h).1.1 (m.up (aux_le_lem_9272 a m.2.1) fun A u => ((aux_sym_6034 a).1 u).1)).2.2)
theorem lift (h : T ∈ aux_sym_10858 g r) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    ∃ T', aux_sym_358 T' = τ ∧ ∀ 𝔩, aux_sym_2832.aux_sym_5787 𝔩 T → τ ∈ aux_sym_9078.aux_sym_179 (aux_sym_68 𝔩) (aux_sym_358 T) → T' ∈ aux_sym_2832.aux_sym_179 𝔩 T := by
  obtain ⟨v, s, aux_sym_4960, w⟩ := (a.l.fld_2166 g r T h).1
  obtain ⟨g1, -, g2⟩ := (a.l.fld_164 g r).1 ℚ
  obtain ⟨c1, c2, -⟩ := a.l.fld_558 g r
  have q : aux_sym_2832.aux_decl_405 (aux_sym_2832.aux_sym_175 1 v s) := (g1 _).2 ⟨1, one_mem _, v, s, aux_sym_4960, rfl⟩
  have pc : ∀ A, auxDef_2505 A → aux_sym_8626 (aux_sym_2832.aux_sym_175 1 v s * A * (aux_sym_2832.aux_sym_175 1 v s)⁻¹) = aux_sym_8626 A := fun A u => by
    obtain ⟨c, b, v', S, u', -, rfl⟩ := (aux_iff_lem_698 a).1 u
    rw [(g2 1 (one_mem _) v s).2.2 c b v' S u', mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det q.1), aux_eq_lem_15271 a,
      aux_eq_lem_15271 a, inv_one, mul_one, one_mul]
  have ta : ∀ X ∈ aux_sym_10858 g r, aux_sym_358 (complexDef_601 (aux_sym_2832.aux_sym_175 1 v s) X) = aux_sym_358 X := fun X u => by
    have m := ((a.l.aux_sym_8447 g r X u).2.2.2 _ q).1
    have e := (c2 (aux_sym_358 X) u.2 (aux_sym_4028 X) _ (c1 X u).2.1).2.2.2.2 1 (one_mem _) v s aux_sym_4960
    rw [show aux_sym_2832.aux_sym_283 _ _ _ = X from (c1 X u).1, ((a.G.f.fld_1768 g).2.2.1 _).1] at e
    rw [e]
    ext i j
    simp [aux_sym_358, aux_sym_2832.aux_sym_283]
  generalize aux_sym_2832.aux_sym_175 1 v s = α at q pc ta w
  obtain ⟨q', -, -, t⟩ := a.l.fld_664 g r α q
  have d := SymplecticGroup.symplectic_det q.1
  have m := ((a.l.aux_sym_8447 g r T h).2.2.2 _ q).1
  obtain ⟨m', e1, e2, aux_sym_7858, -⟩ := c2 τ hτ (aux_sym_4028 (complexDef_601 α T)) _ (c1 _ m).2.1
  obtain ⟨m'', -, mu⟩ := (a.l.aux_sym_8447 g r _ m').2.2.2 _ q'
  refine ⟨_, by rw [← ta _ m'', ← mu α q, mul_nonsing_inv _ d, ((a.G.f.fld_1768 _).2.2.1 _).1, e1], fun 𝔩 n u => ?_⟩
  obtain ⟨h_step_24355, c⟩ := (a.G.f.fld_2676 _ α q.1).1 𝔩
  obtain ⟨t1, -, t2, -⟩ := (t 𝔩 h_step_24355 c).2.2 T h
  have n' := t1 n
  have w' := (((a.l.fld_1691 g r).2.2 _ m).2.2.2.1 h_step_24355 n'.2.1).1 n' w
  obtain ⟨n0, d0⟩ := aux_eq_lem_3487 a n' w'
  obtain ⟨n1, d1, -⟩ := aux_lem_13849 a n'
  have aux_sym_1403 : ∀ {𝔞 𝔟 : aux_sym_9078.Lie g} τ, 𝔞 ≤ 𝔟 → aux_sym_9078.aux_sym_179 𝔞 τ ⊆ aux_sym_9078.aux_sym_179 𝔟 τ := fun τ s _ u => ⟨u.1, Submodule.span_mono (Set.image_mono s) u.2⟩
  have e := (((a.G.f.fld_700 g _ _ n0).2.2.2.1 _ n1).2 (aux_sym_1403 _ (aux_le_lem_8588 a))).2 (by omega)
  have : aux_sym_2832.aux_sym_283 τ (aux_sym_4028 (complexDef_601 α T)) (aux_sym_9323 (complexDef_601 α T)) ∈ aux_sym_2832.aux_sym_179 h_step_24355 (complexDef_601 α T) := by
    rw [(((a.l.fld_2166 g r _ m).2.2.1 h_step_24355 n'.2.1 w').2.2.2 n').2.1, e, ta T h]
    refine ⟨m', e1.symm ▸ aux_sym_1403 _ (LieSubalgebra.lieSpan_mono ?_) u, by simp [e2], by simp [aux_sym_7858]⟩
    rintro _ ⟨A, s, rfl⟩
    exact ⟨_, (c A).1 s, pc A (n.2.1 A s)⟩
  obtain ⟨X, u, e⟩ := t2.ge this
  rwa [← e, ← ((a.l.aux_sym_8447 g r X u.1).2.2.2 _ q).2.2 _ q', nonsing_inv_mul _ d, ((a.G.f.fld_1768 _).2.2.1 _).1]
theorem aux_eq_lem_11943 (h : aux_sym_2832.aux_sym_5787 𝔩 T) (w : T' ∈ aux_sym_2832.aux_sym_179 𝔩 T) (u : aux_decl_215 g 𝔲 ≤ 𝔩) (u' : aux_decl_215 g h_step_2034 ≤ 𝔩) :
    aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 h_step_2034 T') T' + aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_2832.aux_sym_2974 𝔲 T) T = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 𝔲 T) T + aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_2832.aux_sym_2974 h_step_2034 T') T' := by
  obtain ⟨h', e, m⟩ := (a.l.fld_256 g r 𝔩 T h).2.1 T' w
  have k : ∀ 𝔲 T, aux_sym_2832.aux_sym_5787 𝔩 T → aux_decl_215 g 𝔲 ≤ 𝔩 → aux_sym_2832.aux_sym_7570 (𝔩 ⊔ aux_sym_2832.aux_sym_2974 𝔲 T) T ∧
      aux_sym_2832.aux_sym_5355 (𝔩 ⊔ aux_sym_2832.aux_sym_2974 𝔲 T) T + aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_2832.aux_sym_2974 𝔲 T) T = aux_sym_2832.aux_sym_5355 𝔩 T + aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 𝔲 T) T := fun 𝔲 T h u => by
    obtain ⟨-, -, -, k, -, k'⟩ := (a.l.fld_1691 g r).2.2 T h.1
    have m := (k' 𝔲 (aux_le_lem_1375 a fun A s => h.2.1 A (u s)).2).1
    have := ((a.l.fld_256 g r 𝔩 T h).2.2.2.1 _ (m.aux_sym_9307 a.l)).2.2.2.2 (sup_le ((k 𝔩 h.2.1).1 h) (u.trans 𝔩.le_normalizer))
    exact ⟨m.up le_sup_right this.1.2.1, this.2⟩
  obtain ⟨b, aux_sym_5336⟩ := k 𝔲 T h u
  obtain ⟨b', aux_sym_5555⟩ := k h_step_2034 T' h' u'
  have c := b.aux_lem_26489.1 (aux_sym_2832.aux_subset_lem_45 le_sup_left _ w)
  have c' := b'.aux_lem_26489.1 (aux_sym_2832.aux_subset_lem_45 le_sup_left _ (e.ge (aux_sym_2832.aux_mem_lem_1481 𝔩 h.1)))
  rw [show 𝔩 ⊔ aux_sym_2832.aux_sym_2974 h_step_2034 T' = 𝔩 ⊔ aux_sym_2832.aux_sym_2974 𝔲 T from le_antisymm (sup_le le_sup_left (sup_le (c.aux_le_lem_7911 a.l) (u'.trans le_sup_left)))
    (sup_le le_sup_left (sup_le (c'.aux_le_lem_7911 a.l) (u.trans le_sup_left))), b.aux_eq_lem_13396 a.l c] at aux_sym_5555
  omega
end

section
open aux_sym_9078 (aux_sym_3628)
open aux_sym_2832 (auxDef_2505 aux_sym_358 aux_sym_10858 aux_decl_215)
open AuxNs6218
variable {g r : ℕ} {B : AuxNs6218 g} {𝔩 𝔨 : aux_sym_9078.Lie (g + r)} {T T' : aux_sym_3628 (g + r)} {𝔲 h_step_2034 : aux_sym_2832.Sub r} {l k : B.L r} {x z : B.P r}
def aux_decl_220 (B : AuxNs6218 g) (𝔩 : aux_sym_9078.Lie (g + r)) : aux_sym_5898 B.aux_sym_9779.n := (aux_sym_68 𝔩).toSubmodule.comap B.ρ
def aux_sym_4565 (l : B.L r) : aux_sym_5898 B.E.n := l.2 ⊓ aux_sym_6869 (B.e ∘ .inl) (aux_decl_220 B l.1)
theorem aux_le_lem_2257 (h : 𝔩 ≤ 𝔨) : aux_decl_220 B 𝔩 ≤ aux_decl_220 B 𝔨 := fun _ u => aux_le_lem_9372 h u
theorem aux_lem_30871 (h : l ≤ k) : aux_sym_4565 l ≤ aux_sym_4565 k := inf_le_inf h.2 fun _ u => aux_le_lem_2257 h.1 u
theorem aux_sym_8685 : B.aux_decl_311 x ∘ (B.e ∘ .inl) = B.π (aux_sym_358 x.1) := aux_sym_6641 _ _
theorem aux_mem_lem_2124 (h : T ∈ aux_sym_10858 g r) : B.π (aux_sym_358 T) ∈ B.aux_sym_9779.X := B.aux_sym_10830.2.2.2.2.1.mapsTo h.2
theorem aux_lem_4089 (h : x ∈ B.X r) : B.aux_decl_311 x ∈ B.E.X := (B.aux_sym_10405.2.1 _ _).2 ⟨aux_mem_lem_2124 h.1, h.2⟩
theorem aux_mem_lem_1638 (h : x.1 ∈ aux_sym_10858 g r) (h' : B.aux_decl_311 x ∈ B.E.X) : x ∈ B.X r := ⟨h, ((B.aux_sym_10405.2.1 _ _).1 h').2⟩
variable (a : AuxStruct182)
include a
theorem aux_eq_lem_13396 (p : ∀ A ∈ l.1, auxDef_2505 A) : aux_sym_5355 l x = aux_sym_2832.aux_sym_5355 (l.1 ⊓ aux_sym_6 g r) x.1 + B.E.aux_sym_5355 (aux_sym_4565 l) (B.aux_decl_311 x) := by
  rw [aux_sym_5355, aux_sym_4565, ← Submodule.span_eq (aux_sym_6869 _ _)]
  exact congrArg (fun S => _ + B.E.aux_sym_5355 (l.2 ⊓ Submodule.span ℚ S) (B.aux_decl_311 x)) (Set.ext fun _ => (aux_iff_lem_1789 a p).symm)
theorem aux_eq_lem_8529 (h : aux_sym_2832.aux_sym_5787 𝔩 T) (w : T' ∈ aux_sym_2832.aux_sym_179 𝔩 T) : aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_6 g r) T' = aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_6 g r) T := by
  obtain ⟨h', -, m⟩ := (a.l.fld_256 g r 𝔩 T h).2.1 T' w
  obtain ⟨n, e, s⟩ := aux_lem_13849 a h
  have e' := (aux_lem_13849 a h').2.1
  have := ((a.G.f.fld_700 g _ _ n).2.1 _ (s T' w)).2.2
  omega
theorem aux_lem_23028 (s : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) (h : T ∈ aux_sym_10858 g r) : aux_sym_2832.aux_sym_7570 (aux_sym_2832.aux_sym_2974 𝔲 T) T := (((a.l.fld_1691 g r).2.2 T h).2.2.2.2.2 𝔲 s).1
theorem aux_sym_8084 (h : aux_sym_5787 l x) (h' : aux_sym_5787 k x) : aux_sym_5787 (l ⊓ k) x ∧ aux_sym_179 (l ⊓ k) x = aux_sym_179 l x ∩ aux_sym_179 k x := by
  obtain ⟨n, e, -⟩ := (a.l.fld_256 g r _ _ h.1).2.2.2.1 _ h'.1
  exact ⟨⟨n, aux_lem_24833 h.2 h'.2⟩, Set.ext fun z => ⟨fun u => ⟨⟨(e.le u.1).1, aux_subset_lem_45 inf_le_left u.2⟩, (e.le u.1).2,
    aux_subset_lem_45 inf_le_right u.2⟩, fun u => ⟨e.ge ⟨u.1.1, u.2.1⟩, u.1.2.1, aux_eq_lem_7561.ge ⟨u.1.2.2, u.2.2.2⟩⟩⟩⟩
variable (d : auxDef_4049)
include d
theorem aux_eq_lem_559 (h : aux_sym_2832.aux_sym_5787 𝔩 T) : B.aux_sym_9779.aux_sym_5787 (aux_decl_220 B 𝔩) (B.π (aux_sym_358 T)) ∧
    aux_sym_2832.aux_sym_5355 𝔩 T = aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_6 g r) T + B.aux_sym_9779.aux_sym_5355 (aux_decl_220 B 𝔩) (B.π (aux_sym_358 T)) ∧
    ∀ T' ∈ aux_sym_2832.aux_sym_179 𝔩 T, B.π (aux_sym_358 T') ∈ B.aux_sym_9779.aux_sym_179 (aux_decl_220 B 𝔩) (B.π (aux_sym_358 T)) := by
  obtain ⟨n, e, s⟩ := aux_lem_13849 a h
  obtain ⟨d1, d2, d3⟩ := ((d g _ _ _ B.aux_sym_10830).2 _ n.1).2 _ n.2.1
  exact ⟨d1.1 n, e.trans (congrArg _ d3), fun T' u => d2.le ⟨_, s T' u, rfl⟩⟩
theorem aux_eq_lem_11440 (s : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) (h : T ∈ aux_sym_10858 g r) : aux_decl_220 B (aux_sym_2832.aux_sym_2974 𝔲 T) = B.aux_sym_9779.aux_decl_364 (B.π (aux_sym_358 T)) := by
  rw [aux_decl_220, aux_eq_lem_13116 a s h, ((d g _ _ _ B.aux_sym_10830).2 (aux_sym_358 T) h.2).1]
theorem aux_eq_lem_3150 (h : T ∈ aux_sym_10858 g r) {y} (hy : y ∈ B.aux_sym_9779.X) :
    ∃ T', B.π (aux_sym_358 T') = y ∧ ∀ 𝔩, aux_sym_2832.aux_sym_5787 𝔩 T → y ∈ B.aux_sym_9779.aux_sym_179 (aux_decl_220 B 𝔩) (B.π (aux_sym_358 T)) → T' ∈ aux_sym_2832.aux_sym_179 𝔩 T := by
  obtain ⟨τ, s, rfl⟩ := B.aux_sym_10830.2.2.2.2.1.surjOn hy
  obtain ⟨T', rfl, k⟩ := lift a h s
  refine ⟨T', rfl, fun 𝔩 n u => k 𝔩 n ?_⟩
  obtain ⟨τ, v, e⟩ := (((d g _ _ _ B.aux_sym_10830).2 (aux_sym_358 T) h.2).2 _ (aux_lem_19076 a n.2.1)).2.1.ge u
  rwa [← B.aux_sym_10830.2.2.2.2.1.injOn v.1 s e]
theorem aux_eq_lem_16618 (h : aux_sym_5787 l x) : B.E.aux_sym_5787 (aux_sym_4565 l) (B.aux_decl_311 x) ∧ (∀ z ∈ aux_sym_179 l x, B.aux_decl_311 z ∈ B.E.aux_sym_179 (aux_sym_4565 l) (B.aux_decl_311 x)) ∧
    ∀ y ∈ B.E.aux_sym_179 (aux_sym_4565 l) (B.aux_decl_311 x), ∃ z ∈ aux_sym_179 l x, B.aux_decl_311 z = y := by
  obtain ⟨n, -, s⟩ := aux_eq_lem_559 (B := B) a d h.1
  refine ⟨aux_lem_24833 h.2 ((aux_sym_6636 B.aux_sym_10405).aux_sym_9307 h.2.1 (by rwa [aux_sym_8685])), fun z u => ⟨u.2.1, aux_eq_lem_7561.ge ⟨u.2.2, aux_iff_lem_2020.2 ?_⟩⟩, fun y u => ?_⟩
  · rw [Pi.sub_comp, aux_sym_8685, aux_sym_8685]; exact (s _ u.1).2
  · obtain ⟨y, y', rfl⟩ := aux_eq_lem_12433 B.e y
    have v := ((B.aux_sym_10405.2.1 _ _).1 u.1).1
    obtain ⟨T', rfl, k⟩ := aux_eq_lem_3150 a d h.1.1 v
    have w := aux_iff_lem_2020.1 (aux_eq_lem_7561.le u.2).2
    rw [Pi.sub_comp, aux_sym_8685, aux_sym_6641] at w
    exact ⟨(T', y'), ⟨k _ h.1 ⟨v, w⟩, aux_subset_lem_45 inf_le_left u⟩, rfl⟩
theorem aux_eq_lem_12220 (s : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) (h : x ∈ B.X r) : aux_sym_5355 (aux_sym_2974 𝔲 x) x = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 𝔲 x.1 ⊓ aux_sym_6 g r) x.1 + B.E.sd (B.aux_decl_311 x) := by
  have := (aux_sym_6636 B.aux_sym_10405).aux_decl_364 (y := B.aux_decl_311 x) (aux_sym_8685 (x := x) ▸ aux_mem_lem_2124 h.1)
  rw [aux_sym_8685, ← aux_eq_lem_11440 a d s h.1] at this
  rw [aux_eq_lem_13396 a (aux_lem_23028 a s h.1).2.1, show aux_sym_4565 (aux_sym_2974 𝔲 x) = B.E.aux_decl_364 (B.aux_decl_311 x) from inf_eq_left.2 this]
  rfl
variable (y : AuxStruct44)
include y
theorem aux_eq_lem_5337 (h : aux_sym_2832.aux_sym_5787 𝔩 T) (h' : aux_sym_2832.aux_sym_5787 𝔨 T) :
    B.aux_sym_9779.aux_sym_5355 (aux_decl_220 B (𝔩 ⊓ 𝔨)) (B.π (aux_sym_358 T)) = B.aux_sym_9779.aux_sym_5355 (aux_decl_220 B 𝔩 ⊓ aux_decl_220 B 𝔨) (B.π (aux_sym_358 T)) := by
  obtain ⟨n, e, -⟩ := (a.l.fld_256 g r _ _ h).2.2.2.1 _ h'
  obtain ⟨n', -, s⟩ := aux_eq_lem_559 (B := B) a d n
  refine le_antisymm (aux_le_lem_2017 (le_inf (aux_le_lem_2257 inf_le_left) (aux_le_lem_2257 inf_le_right)))
    ((y.aux_sym_5791 _ _ _ (aux_lem_24833 (aux_eq_lem_559 a d h).1 (aux_eq_lem_559 a d h').1)).2.1 _ n' fun v u => ?_).1
  obtain ⟨T', rfl, k⟩ := aux_eq_lem_3150 a d h.1 u.1
  exact s T' (e.ge ⟨k _ h (aux_subset_lem_45 inf_le_left u), k _ h' (aux_subset_lem_45 inf_le_right u)⟩)
theorem aux_eq_lem_10519 (h : aux_sym_2832.aux_sym_5787 𝔩 T) (s : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) : aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 𝔲 T) T = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 𝔲 T ⊓ aux_sym_6 g r) T + B.aux_sym_9779.sd (B.π (aux_sym_358 T)) ∧
    aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_2832.aux_sym_2974 𝔲 T) T = aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_2832.aux_sym_2974 𝔲 T ⊓ aux_sym_6 g r) T + B.aux_sym_9779.aux_sym_5355 (aux_decl_220 B 𝔩 ⊓ B.aux_sym_9779.aux_decl_364 (B.π (aux_sym_358 T))) (B.π (aux_sym_358 T)) := by
  have m := (aux_lem_23028 a s h.1).aux_sym_9307 a.l
  rw [AuxStruct54.sd, ← aux_eq_lem_11440 a d s h.1, ← aux_eq_lem_5337 a d y h m]
  exact ⟨(aux_eq_lem_559 a d m).2.1, (aux_eq_lem_559 a d (aux_lem_30043 a h m)).2.1⟩
theorem aux_lem_2567 (B : AuxNs6218 g) (h : aux_sym_2832.aux_sym_5787 𝔩 T) (w : T' ∈ aux_sym_2832.aux_sym_179 𝔩 T) (u : aux_decl_215 g 𝔲 ≤ 𝔩) (u' : aux_decl_215 g h_step_2034 ≤ 𝔩) :
    aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 h_step_2034 T' ⊓ aux_sym_6 g r) T' + aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_2832.aux_sym_2974 𝔲 T ⊓ aux_sym_6 g r) T =
      aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 𝔲 T ⊓ aux_sym_6 g r) T + aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_2832.aux_sym_2974 h_step_2034 T' ⊓ aux_sym_6 g r) T' := by
  obtain ⟨n, -, s⟩ := aux_eq_lem_559 (B := B) a d h
  have e1 := aux_eq_lem_11943 a h w u u'
  have e2 := aux_lem_6584 y n (s T' w)
  have aux_sym_7858 := aux_eq_lem_10519 (B := B) a d y h (aux_le_lem_1375 a fun A v => h.2.1 A (u v)).2
  have aux_sym_755 := aux_eq_lem_10519 (B := B) a d y ((a.l.fld_256 g r 𝔩 T h).2.1 T' w).1 (aux_le_lem_1375 a fun A v => h.2.1 A (u' v)).2
  omega
end
open AuxNs6218

theorem aux_sym_10099 (a : AuxStruct182) (y : AuxStruct44) (d : auxDef_4049) : finrankDef_40 := fun g r B => by
  refine ⟨fun 𝔲 s x h => ?_, fun l x => ⟨fun h => ⟨⟨h.1.aux_sym_9307 a.l, aux_lem_4423 h.2⟩, fun z => and_congr h.1.aux_lem_26489
    ⟨fun u => ⟨u.1, h.2.2.1, by simpa using add_mem u.2 h.2.2.2⟩, fun u => ⟨u.1, sub_mem u.2.2 h.2.2.2⟩⟩⟩, fun h =>
    ⟨⟨aux_sym_2832.aux_mem_lem_1481 _ h.1.1, h.2.1, by simp⟩, fun z u => aux_mem_lem_1638 u.1.1 u.2.1, fun z u => ?_, fun k h' => ?_⟩⟩⟩
  · obtain ⟨m, n, e, -⟩ := ((a.l.fld_1691 g r).2.2 _ h.1).2.2.2.2.2 𝔲 s
    refine ⟨⟨m, aux_lem_32166 (aux_lem_4089 h)⟩, ⟨n, aux_lem_18342 (aux_lem_4089 h)⟩, ?_, ?_⟩
    · rw [aux_eq_lem_13396 a n.2.1, aux_sym_4565, bot_inf_eq, aux_eq_zero_lem_1497, inf_eq_left.2 (aux_le_lem_1375 a n.2.1).1]; exact e
    · rw [aux_eq_lem_12220 a d s h, (aux_lem_13849 a (m.aux_sym_9307 a.l)).2.1, aux_eq_lem_13116 a s h.1, aux_sym_9078.sd]; omega
  · obtain ⟨n, e, -⟩ := (a.l.fld_256 g r _ _ h.1).2.1 _ u.1
    obtain ⟨f1, f2, -⟩ := aux_eq_lem_16618 a d h
    have m := ((y.aux_sym_5791 _ _ _ f1).1 _ (f2 z u)).2
    have m' := aux_eq_lem_8529 a h.1 u.1
    refine ⟨⟨n, ((y.aux_sym_5791 _ _ _ h.2).1 _ u.2).1⟩, Set.ext fun w => and_congr (by rw [e]) (and_congr_right fun _ =>
      ⟨fun v => by simpa using add_mem v u.2.2, fun v => by simpa using sub_mem v u.2.2⟩),
      by rw [aux_eq_lem_13396 a h.1.2.1, aux_eq_lem_13396 a h.1.2.1, m, m'], fun 𝔲 v => ?_⟩
    have s := (aux_le_lem_1375 a fun A t => h.1.2.1 A (v t)).2
    rw [aux_eq_lem_12220 a d s (aux_mem_lem_1638 u.1.1 u.2.1), aux_eq_lem_12220 a d s (aux_mem_lem_1638 h.1.1 h.2.1), aux_eq_lem_13396 a h.1.2.1,
      aux_eq_lem_13396 a (l := l ⊓ aux_sym_2974 𝔲 x) fun A t => h.1.2.1 A t.1]
    have e1 : _ + aux_sym_2832.aux_sym_5355 ((l ⊓ aux_sym_2974 𝔲 x).1 ⊓ aux_sym_6 g r) x.1 = _ := aux_lem_2567 a d y B h.1 u.1 v v
    have e2 := aux_lem_6584 y f1 (f2 z u)
    have aux_sym_7858 := aux_sym_2832.aux_le_lem_2017 (inf_le_inf_right (aux_sym_6 g r) (inf_le_left (a := l.1) (b := aux_sym_2832.aux_sym_2974 𝔲 z.1))) z.1
    have aux_sym_755 := aux_le_lem_2017 (y := B.aux_decl_311 z) (inf_le_left (a := aux_sym_4565 l) (b := B.E.aux_decl_364 (B.aux_decl_311 z)))
    have aux_sym_6595 : B.E.aux_sym_5355 (aux_sym_4565 (l ⊓ aux_sym_2974 𝔲 x)) (B.aux_decl_311 x) ≤ B.E.aux_sym_5355 (aux_sym_4565 l ⊓ B.E.aux_decl_364 (B.aux_decl_311 x)) (B.aux_decl_311 x) :=
      aux_le_lem_2017 (le_inf (aux_lem_30871 inf_le_left) fun _ t => t.1.2)
    omega
  · obtain ⟨n, e⟩ := aux_sym_8084 a h h'
    obtain ⟨f1, f2, aux_sym_2616⟩ := aux_eq_lem_16618 a d h
    obtain ⟨g1, g2, aux_sym_8244⟩ := aux_eq_lem_16618 a d n
    have e1 : aux_sym_2832.aux_sym_5355 ((l ⊓ k).1 ⊓ aux_sym_6 g r) x.1 ≤ _ := aux_sym_2832.aux_le_lem_2017 (inf_le_inf_right (aux_sym_6 g r) (inf_le_left (a := l.1) (b := k.1))) x.1
    have e2 := aux_le_lem_2017 (y := B.aux_decl_311 x) (aux_lem_30871 (inf_le_left (a := l) (b := k)))
    have q : ∀ T, aux_sym_2832.aux_sym_5787 l.1 T → aux_sym_2832.aux_sym_5787 k.1 T → (aux_sym_2832.aux_sym_179 l.1 T ∩ aux_sym_2832.aux_sym_179 (aux_sym_6 g r) T ⊆ aux_sym_2832.aux_sym_179 k.1 T ↔
        aux_sym_2832.aux_sym_5355 (l.1 ⊓ aux_sym_6 g r) T ≤ aux_sym_2832.aux_sym_5355 ((l ⊓ k).1 ⊓ aux_sym_6 g r) T) := fun T s t => by
      obtain ⟨s', e, -⟩ := (a.l.fld_256 g r _ _ s).2.2.2.1 _ (aux_lem_6245 a s.1)
      rw [← e, ((a.l.fld_256 g r _ _ s').2.2.2.1 _ t).2.2.2.1, inf_right_comm]; rfl
    rw [aux_eq_lem_13396 a h.1.2.1, aux_eq_lem_13396 a n.1.2.1]
    refine ⟨n, e, by omega, fun s => add_le_add ((q _ h.1 h'.1).1 fun T u => (@s (T, x.2) ⟨u.1, ?_⟩).1)
      ((y.aux_sym_5791 _ _ _ f1).2.1 _ g1 fun v u => ?_).1, fun s z u => ?_⟩
    · have := ((aux_eq_lem_559 (B := B) a d (aux_lem_6245 a h.1.1)).2.2 T u.2).2
      rw [show aux_decl_220 B (aux_sym_6 g r) = ⊥ from le_bot_iff.1 fun b t => B.aux_sym_10830.1 (((LieSubalgebra.mem_bot _).1
        (aux_le_lem_7343 a (aux_le_lem_9372 (aux_le_lem_8325 a) t))).trans B.ρ.map_zero.symm), aux_lem_2528] at this
      rw [show B.aux_decl_311 (T, x.2) = B.aux_decl_311 x from congrArg (aux_sym_2902.aux_sym_297 B.e · x.2) (sub_eq_zero.1 this)]
      exact ⟨h.2.1, by simp⟩
    · obtain ⟨z, t, rfl⟩ := aux_sym_2616 v u
      exact g2 z (e.ge ⟨t, s t⟩)
    · have v := (((y.aux_sym_5791 _ _ _ g1).2.1 _ f1 (aux_subset_lem_45 (aux_lem_30871 inf_le_left))).2 (by omega)).ge (f2 z u)
      obtain ⟨w, t, c⟩ := aux_sym_8244 _ v
      obtain ⟨t1, t2⟩ := e.le t
      obtain ⟨n1, c1, -⟩ := (a.l.fld_256 g r _ _ h.1).2.1 _ t1.1
      obtain ⟨aux_sym_6544, c2, -⟩ := (a.l.fld_256 g r _ _ h'.1).2.1 _ t2.1
      refine ⟨c2.le ((q _ n1 aux_sym_6544).2 (by rw [aux_eq_lem_8529 a h.1 t1.1, aux_eq_lem_8529 a n.1 t.1]; omega) ⟨c1.ge u.1, aux_mem_lem_797 a t.1.1 u.1.1
        (B.aux_sym_10830.2.2.2.2.1.injOn u.1.1.2 t.1.1.2 ?_)⟩), c ▸ t2.2⟩
      exact aux_sym_8685.symm.trans (c ▸ aux_sym_8685)

theorem aux_lem_28209 (a : AuxStruct182) (d : auxDef_4049) : auxDef_4440 := fun g r B l x k h e => by
  have e' : ∀ w, w ∈ aux_sym_4713 k ↔ aux_sym_2902.aux_sym_297 B.e 0 w ∈ aux_sym_4713 l.2 := fun w => by
    simp only [aux_lem_33201, e, aux_lem_28665, show ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ (0 : aux_sym_3583 B.aux_sym_9779.n ℝ) = 0 from fun φ => funext fun _ => φ.map_zero]
  have n : B.D.aux_sym_5787 k x.2 := ⟨(aux_mem_lem_1638 h.1.1 h.2.1).2, fun b u c v => (e _).2 (by
    simpa only [B.aux_sym_10405.1, aux_eq_lem_9546, mulVec_zero] using h.2.2.1 _ ((e b).1 u) _ ((e c).1 v)), fun b u => (e' _).2 (by
    simpa only [aux_decl_311, B.aux_sym_10405.1, aux_eq_lem_9546, mulVec_zero] using aux_sym_10238 h.2.2.2 _ ((e' _).1 (aux_sym_7515 u)))⟩
  obtain ⟨n', m, -⟩ := aux_eq_lem_559 (B := B) a d h.1
  have := aux_sym_5442 (W := aux_sym_4713 (aux_sym_4565 l) ⊓ B.E.pp (B.aux_decl_311 x)) (W₁ := aux_sym_4713 (aux_decl_220 B l.1) ⊓ B.aux_sym_9779.pp (B.π (aux_sym_2832.aux_sym_358 x.1))) (W₂ := aux_sym_4713 k ⊓ B.D.pp x.2)
    (LinearMap.funLeft ℝ ℝ (B.e ∘ .inl)) (LinearMap.funLeft ℝ ℝ (B.e ∘ .inr))
    (fun w u => ⟨(aux_iff_lem_2020 (w := w)).1 (aux_eq_lem_7561.le u.1).2, aux_sym_8685 (x := x) ▸ (aux_sym_6636 B.aux_sym_10405).pp u.2⟩) fun w u v => ⟨by
      obtain ⟨b, c, rfl⟩ := aux_eq_lem_12433 B.e w
      obtain rfl : b = 0 := (aux_sym_6641 b c).symm.trans v
      have := (aux_lem_3101 B.aux_sym_10405).pp u.2
      rw [aux_decl_311, aux_sym_4129, aux_sym_4129] at this
      show aux_sym_2902.aux_sym_297 B.e 0 c ∘ (B.e ∘ .inr) ∈ _
      rw [aux_sym_4129]; exact ⟨(e' c).2 (aux_eq_lem_7561.le u.1).1, this⟩, aux_lem_20070 v⟩
  rw [finrank_eq_lem_40 (aux_eq_lem_16618 a d h).1, finrank_eq_lem_40 n', finrank_eq_lem_40 n] at this
  exact ⟨n, by rw [aux_eq_lem_13396 a h.1.2.1]; omega⟩

theorem aux_lem_13414 (a : AuxStruct182) (y : AuxStruct44) : auxDef_13348 := fun g r B => by
  obtain ⟨m1, aux_sym_1112, -⟩ := a.l.aux_sym_3307 g r
  refine ⟨fun l x h => ?_, fun P c₀ c N p => ?_⟩
  · obtain ⟨N, u⟩ := m1 l.1
    obtain ⟨N', v⟩ := (y.aux_sym_10256 _ _ _ h.2).1
    exact ⟨max N N', aux_sym_2832.aux_lem_21235 u (le_max_left _ _), N', le_max_right _ _, v⟩
  · obtain ⟨𝒩, f, k⟩ := aux_sym_1112 c N p
    refine ⟨𝒩 ×ˢ ⋃ N' ∈ Set.Iic N, {U | B.E.AuxNs313 U N' ∧ ∃ y, B.E.aux_sym_22 P c y ∧ B.E.aux_sym_5787 U y},
      f.prod ((Set.finite_Iic N).biUnion fun N' _ => y.find _ P c N' p), fun l x u ⟨s, N', s', t⟩ => ?_⟩
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := k l.1 x.1 u.1 s
    refine ⟨fun h => ⟨aux_sym_5336 h.1, Set.mem_biUnion s' ⟨t, _, u.2.2, aux_lem_4423 h.2⟩⟩, fun h => ?_⟩
    obtain ⟨𝔩, v1, v2, v3, aux_sym_5719⟩ := aux_sym_5555 h.1
    exact ⟨(𝔩, l.2), ⟨v1, Set.mem_biUnion s' ⟨t, _, u.2.2, h.2⟩⟩, v2, rfl, ⟨v3, h.2⟩, aux_sym_5719⟩

theorem aux_lem_1214 (a : AuxStruct182) (y : AuxStruct44) (d : auxDef_4049) : finrankDef_73 := by
  rintro g r B E' e' h l 𝔮 h_step_15204 𝔲 aux_sym_2540 t x ⟨T', y'⟩ s u q ⟨n, w, q', w', p⟩
  change aux_sym_3583 B.E.n ℝ at y'
  dsimp only at w q' w' p
  have aux_sym_6544 := ((y.aux_sym_5791 _ _ _ n.2).1 _ w').1
  have aux_sym_619 := aux_eq_zero_lem_761 w'.1 p
  refine ⟨?_, (aux_lem_6584 y n.2 w').trans (by rw [aux_sym_619, add_zero]), fun x'' v =>
    aux_eq_lem_6347 y aux_sym_6544 ⟨v.2.2.2.1.1, by simpa using sub_mem v.2.2.2.1.2 w'.2⟩ p v.2.2.2.2⟩
  have u₁ := s.le.2.2.2.trans inf_le_right
  obtain ⟨c₁, s₁⟩ := aux_le_lem_1375 a fun A v => n.1.2.1 A (u₁ v)
  have s₀ := (aux_le_lem_1375 a fun A v => n.1.2.1 A (u v)).2
  have n1 := ((a.l.fld_256 g r _ _ n.1).2.1 _ w).1
  have m := (aux_lem_23028 a s₀ n.1.1).aux_sym_9307 a.l
  obtain ⟨p1, -, p2⟩ := aux_eq_lem_559 (B := B) a d n.1
  have e1 := (a.l.fld_1646 g r _ _ _ _ _ _ _ s u q w q').1
  have e2 := aux_eq_lem_11943 a n.1 w u u₁
  have aux_sym_7858 : _ + aux_sym_2832.aux_sym_5355 ((l ⊓ aux_sym_2974 𝔲 x).1 ⊓ aux_sym_6 g r) x.1 = _ := aux_lem_2567 a d y B n.1 w u u₁
  have aux_sym_755 := (aux_eq_lem_10519 (B := B) a d y n1 s₁).2
  have aux_sym_6595 : _ ≤ aux_sym_2832.aux_sym_5355 (l.1 ⊓ aux_sym_2832.aux_sym_2974 aux_sym_2540 T' ⊓ aux_sym_6 g r) T' := (((a.l.fld_1691 g r).2.2 _ w.1).2.2.2.2.2 _ s₁).2.2.1.ge.trans
    (aux_sym_2832.aux_le_lem_2017 (le_inf (le_inf u₁ le_sup_right) c₁) T')
  have G : B.aux_decl_311 x ∘ aux_sym_2902.aux_sym_297 e' (B.e ∘ .inl) id = aux_sym_2902.aux_sym_297 e' (B.π (aux_sym_2832.aux_sym_358 x.1)) (B.aux_decl_311 x) := by rw [aux_lem_28665, aux_sym_8685]; rfl
  have aux_sym_10825 := (h.2.1 _ _).2 ⟨p1.1, n.2.1⟩
  have G2 := (h.2.1 _ _).2 ⟨aux_mem_lem_2124 w.1, w'.1⟩
  have aux_sym_8744 := fun V => aux_eq_lem_6027 (V := V) (aux_lem_8017 h (aux_sym_6636 B.aux_sym_10405)) (aux_lem_3101 h) (fun i => aux_eq_lem_11551 i) n.2.1 (G ▸ aux_sym_10825)
  rw [G] at aux_sym_8744
  have aux_sym_8197 := aux_lem_6584 y (aux_lem_24833 ((aux_sym_6636 h).aux_sym_9307 aux_sym_10825 (by rwa [aux_sym_6641])) ((aux_lem_3101 h).aux_sym_9307 aux_sym_10825 (by rw [aux_sym_4129]; exact n.2)))
    ⟨G2, aux_eq_lem_7561.ge ⟨aux_iff_lem_2020.2 (by rw [Pi.sub_comp, aux_sym_6641, aux_sym_6641]; exact (p2 _ w).2), aux_iff_lem_2020.2 (by rw [Pi.sub_comp, aux_sym_4129, aux_sym_4129]; exact w'.2)⟩⟩
  have h_step_33036 : E'.sd (aux_sym_2902.aux_sym_297 e' (B.π (aux_sym_2832.aux_sym_358 x.1)) (B.aux_decl_311 x)) = B.E.sd (B.aux_decl_311 x) := by
    simpa only [AuxStruct54.sd, aux_sym_6869, Submodule.comap_top, top_inf_eq] using aux_sym_8744 ⊤
  rw [aux_sym_8744, h_step_33036, aux_eq_zero_lem_206 (y := aux_sym_2902.aux_sym_297 e' (B.π (aux_sym_2832.aux_sym_358 T')) y') fun v b c => by
    obtain ⟨b, b'⟩ := aux_eq_lem_7561.le b
    have aux_sym_8407 := aux_iff_lem_2020.1 (aux_sym_2070.2 ((aux_sym_6636 h).aux_decl_364 (by rw [aux_sym_6641]; exact aux_mem_lem_2124 w.1)) b')
    have aux_sym_6691 := aux_iff_lem_2020.1 (aux_sym_2070.2 ((aux_lem_3101 h).aux_decl_364 (by rw [aux_sym_4129]; exact w'.1)) b')
    have c1 := (aux_sym_6636 h).pp c
    have c2 := (aux_lem_3101 h).pp c
    rw [aux_sym_6641] at aux_sym_8407 c1
    rw [aux_sym_4129] at aux_sym_6691 c2
    exact aux_lem_20070 (aux_lem_2528.le (aux_mem_lem_2417 (aux_lem_18342 (aux_mem_lem_2124 w.1)) (aux_lem_24833 (aux_eq_lem_559 a d n1).1 (aux_lem_4423 (aux_lem_32166 (aux_mem_lem_2124 w.1)))) bot_le
      (by omega) (aux_eq_lem_7561.ge ⟨aux_iff_lem_2020.1 (aux_eq_lem_7561.le b).1, aux_sym_8407⟩) c1)) (aux_lem_2528.le (aux_mem_lem_2417 (aux_lem_18342 w'.1)
      (aux_lem_24833 aux_sym_6544 (aux_lem_4423 (aux_lem_32166 w'.1))) bot_le (by omega) (aux_eq_lem_7561.ge ⟨aux_iff_lem_2020.1 (aux_eq_lem_7561.le b).2, aux_sym_6691⟩) c2)),
    show aux_sym_6869 (aux_sym_2902.aux_sym_297 e' (B.e ∘ .inl) id) (aux_sym_6869 (e' ∘ .inl) (aux_decl_220 B l.1) ⊓ aux_sym_6869 (e' ∘ .inr) l.2) = aux_sym_4565 l from Submodule.ext fun b => by
      show (b ∘ aux_sym_2902.aux_sym_297 e' (B.e ∘ .inl) id) ∘ (e' ∘ .inl) ∈ aux_decl_220 B l.1 ∧ (b ∘ aux_sym_2902.aux_sym_297 e' (B.e ∘ .inl) id) ∘ (e' ∘ .inr) ∈ l.2 ↔ _
      rw [aux_lem_28665, aux_sym_6641, aux_sym_4129]; exact and_comm] at aux_sym_8197
  have aux_sym_8291 : B.E.aux_sym_5355 (aux_sym_4565 (l ⊓ aux_sym_2974 𝔲 x)) (B.aux_decl_311 x) = B.E.aux_sym_5355 (aux_sym_4565 l ⊓ B.E.aux_decl_364 (B.aux_decl_311 x)) (B.aux_decl_311 x) := by
    refine le_antisymm (aux_le_lem_2017 (le_inf (aux_lem_30871 inf_le_left) fun _ t => t.1.2)) (aux_le_lem_9829 fun v b c => ?_)
    obtain ⟨b, b'⟩ := aux_eq_lem_7561.le b
    have aux_sym_8407 := aux_iff_lem_2020.1 (aux_sym_2070.2 ((aux_sym_6636 B.aux_sym_10405).aux_decl_364 (by rw [aux_sym_8685]; exact p1.1)) b')
    have c1 := (aux_sym_6636 B.aux_sym_10405).pp c
    rw [aux_sym_8685] at aux_sym_8407 c1
    rw [← aux_eq_lem_11440 a d s₀ n.1.1] at aux_sym_8407
    exact aux_eq_lem_7561.ge ⟨aux_eq_lem_7561.ge ⟨(aux_eq_lem_7561.le b).1, b'⟩, aux_iff_lem_2020.2 (aux_mem_lem_2417 (aux_eq_lem_559 a d (aux_lem_30043 a n.1 m)).1 (aux_lem_24833 p1 (aux_eq_lem_559 a d m).1)
      (le_inf (aux_le_lem_2257 inf_le_left) (aux_le_lem_2257 inf_le_right)) (aux_eq_lem_5337 a d y n.1 m).ge (aux_eq_lem_7561.ge ⟨aux_iff_lem_2020.1 (aux_eq_lem_7561.le b).2, aux_sym_8407⟩) c1)⟩
  have aux_sym_1340 : aux_sym_5355 (B := B.up h) (aux_sym_2974 aux_sym_2540 (T', y')) (T', y') = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 aux_sym_2540 T' ⊓ aux_sym_6 g r) T' + E'.sd (aux_sym_2902.aux_sym_297 e' (B.π (aux_sym_2832.aux_sym_358 T')) y') :=
    aux_eq_lem_12220 (B := B.up h) a d s₁ ⟨w.1, w'.1⟩
  rw [aux_sym_1340, aux_eq_lem_12220 a d s₀ (aux_mem_lem_1638 n.1.1 n.2.1), aux_eq_lem_13396 a (l := l ⊓ aux_sym_2974 𝔲 x) fun A t => n.1.2.1 A t.1]
  omega
end AuxNs1671.L
