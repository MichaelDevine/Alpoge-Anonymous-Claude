module

public import Proofs.Measure.MeasureMatrixSubmoduleIff2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs6161
open AuxStruct26
universe u
variable {R : Type} [CommRing R] {M N : AuxStruct26.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

def AuxNs1349 (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop :=
  ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem AuxNs1349.aux_eq_lem_120 {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : AuxNs1349 Γ f) (h' : AuxNs1349 Δ f) :
    Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem AuxNs1349.aux_eq_lem_20 {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : AuxNs1349 Γ f) (h' : AuxNs1349 Γ g) :
    f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem AuxNs1349.aux_sym_134 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AuxNs1349 Γ f) :
    Γ.map (aux_sym_10991 R Sum.inl) = ⊤ :=
  Sub.ext fun x => iff_of_true
    (Sub.aux_iff_lem_1537.2 ⟨Sum.elim x fun _ => f (x ()), (h _).2 rfl, rfl⟩) (by simp)

theorem AuxNs1349.aux_sym_227 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AuxNs1349 Γ f) :
    Γ ⊓ Sub.aux_sym_254 (aux_sym_10991 R Sum.inl) ⊥ = ⊥ := by
  refine Sub.ext fun x => ?_
  simp only [Sub.aux_eq_lem_33, Submodule.mem_inf, Sub.aux_iff_lem_777, Sub.aux_eq_lem_65, Submodule.mem_bot,
    h x]
  refine ⟨fun ⟨h1, h0⟩ => funext fun u => ?_, fun hx => by simp [hx]⟩
  have : x (.inl ()) = 0 := congrFun h0 ()
  rcases u with ⟨⟩ | ⟨⟩ <;> simp [h1, this]

theorem aux_exists_lem_576 {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (aux_sym_10991 R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.aux_sym_254 (aux_sym_10991 R Sum.inl) ⊥ = ⊥) : ∃ f, AuxNs1349 Γ f := by
  let π : Γ.1 →ₗ[R] M.W := (LinearMap.proj (.inl ())).comp Γ.1.subtype
  have inj : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).2 fun x hx => Subtype.ext ?_
    have : (x : Unit ⊕ Unit → M.W) ∈ (Γ ⊓ Sub.aux_sym_254 (aux_sym_10991 R Sum.inl) ⊥).1 := by
      simp [funext_iff]
      exact fun _ => hx
    simpa [single] using this
  have surj : Function.Surjective π := fun w => by
    obtain ⟨x, hx, hxw⟩ :=
      Sub.aux_iff_lem_1537.1 (by simp [total] : (fun _ => w) ∈ (Γ.map (aux_sym_10991 R Sum.inl)).1)
    exact ⟨⟨x, hx⟩, congrFun hxw ()⟩
  let e := LinearEquiv.ofBijective π ⟨inj, surj⟩
  refine ⟨(LinearMap.proj (.inr ())).comp (Γ.1.subtype.comp e.symm.toLinearMap),
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have he : e.symm (x (.inl ())) = ⟨x, hx⟩ := e.symm_apply_eq.2 rfl
    simp [he]
  · convert (e.symm (x (.inl ()))).2 using 1
    ext (⟨⟩ | ⟨⟩)
    exacts [(e.apply_symm_apply _).symm, hx]

theorem AuxNs1349.aux_sym_387 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AuxNs1349 Γ f) (φ : M.Hom N) :
    ∃ g, AuxNs1349 (φ.app _ Γ) g := by
  refine aux_exists_lem_576 ?_ ?_
  · rw [← φ.aux_sym_2216, h.aux_sym_134, Hom.aux_eq_lem_15408]
  · rw [show (⊥ : N.Sub Unit) = φ.app Unit ⊥ from (Hom.aux_sym_7875 φ).symm, ← φ.matrix_fld_24,
      ← Hom.aux_eq_lem_2067, h.aux_sym_227, Hom.aux_sym_7875]

def aux_sym_352 (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ :=
  Γ.aux_sym_254 (aux_sym_10991 R (Sum.elim (fun _ => a) fun _ => b))

theorem AuxNs1349.aux_iff_lem_61 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AuxNs1349 Γ f) {a b : μ} {x} :
    x ∈ (aux_sym_352 Γ a b).1 ↔ x b = f (x a) := by
  unfold aux_sym_352
  exact Sub.aux_iff_lem_777.trans (h _)

theorem aux_eq_lem_9575 (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (aux_sym_352 Γ a b) = aux_sym_352 (φ.app _ Γ) a b :=
  φ.matrix_fld_24 _ _

def auxDef_7371 (M : AuxStruct26.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.aux_sym_254 (aux_sym_10991 R Sum.inr - r • aux_sym_10991 R Sum.inl) (⊥ : M.Sub Unit)

theorem alg_hom_lem_194 (r : R) : AuxNs1349 (auxDef_7371 M r) (algebraMap R (Module.End R M.W) r) := by
  intro x
  rw [auxDef_7371, Sub.iff_of_matrix_lem, Sub.aux_eq_lem_65, Submodule.mem_bot, eq_of_matrix_lem_242, aux_eq_lem_12521, aux_eq_lem_8387,
    aux_eq_lem_8387, sub_eq_zero, funext_iff, Module.algebraMap_end_apply]
  exact ⟨fun h => h (), fun h u => by cases u; exact h⟩

theorem aux_eq_lem_16272 (φ : M.Hom N) (r : R) : φ.app _ (auxDef_7371 M r) = auxDef_7371 N r := by
  unfold auxDef_7371
  rw [φ.matrix_fld_24, Hom.aux_sym_7875]

def auxDef_5851 (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (aux_sym_352 Δ (0 : Fin 3) 1 ⊓ aux_sym_352 Γ 1 2).map (aux_sym_10991 R (Sum.elim (fun _ => 0) fun _ => 2))

theorem AuxNs1349.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : AuxNs1349 Γ f)
    (hg : AuxNs1349 Δ g) : AuxNs1349 (auxDef_5851 Γ Δ) (f * g) := by
  intro x
  simp only [auxDef_5851, Sub.aux_iff_lem_1537, Sub.aux_eq_lem_33, Submodule.mem_inf, hg.aux_iff_lem_61, hf.aux_iff_lem_61]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    simp [h1, h2]
  · refine fun hx => ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], by simp [hx], ?_⟩
    ext (⟨⟩ | ⟨⟩) <;> simp

theorem aux_eq_lem_15173 (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (auxDef_5851 Γ Δ) = auxDef_5851 (φ.app _ Γ) (φ.app _ Δ) := by
  unfold auxDef_5851
  rw [φ.aux_sym_2216, Hom.aux_eq_lem_2067, aux_eq_lem_9575, aux_eq_lem_9575]

def matrixDef_259 (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (aux_sym_352 Γ (0 : Fin 3) 1 ⊓ aux_sym_352 Δ 0 2).map
    (Matrix.fromRows (aux_sym_10991 R fun _ => 0) (aux_sym_10991 R (fun _ => 1) + aux_sym_10991 R fun _ => 2))

theorem AuxNs1349.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : AuxNs1349 Γ f)
    (hg : AuxNs1349 Δ g) : AuxNs1349 (matrixDef_259 Γ Δ) (f + g) := by
  intro x
  simp only [matrixDef_259, Sub.aux_sym_206, Sub.aux_eq_lem_33, Submodule.mem_inf, hf.aux_iff_lem_61, hg.aux_iff_lem_61]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    simp [aux_sym_7577, aux_eq_lem_4112, h1, h2]
  · refine fun hx => ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], by simp, ?_⟩
    ext (⟨⟩ | ⟨⟩) <;> simp [aux_sym_7577, aux_eq_lem_4112, hx]

theorem aux_eq_lem_15143 (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (matrixDef_259 Γ Δ) = matrixDef_259 (φ.app _ Γ) (φ.app _ Δ) := by
  unfold matrixDef_259
  rw [φ.aux_sym_2216, Hom.aux_eq_lem_2067, aux_eq_lem_9575, aux_eq_lem_9575]

def auxDef_12018 (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ :=
  (G ⊓ A.aux_sym_254 (aux_sym_10991 R Sum.inl)).map (aux_sym_10991 R Sum.inr)
def auxDef_11524 (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι :=
  (G ⊓ B.aux_sym_254 (aux_sym_10991 R Sum.inr)).map (aux_sym_10991 R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem aux_eq_lem_4283 (A : M.Sub ι) : (auxDef_12018 G A).1 = A.1.map F := by
  ext y
  simp only [auxDef_12018, Sub.aux_iff_lem_1537, Submodule.mem_map, Sub.aux_eq_lem_33, Submodule.mem_inf,
    Sub.aux_iff_lem_777]
  constructor
  · rintro ⟨x, ⟨hx, hA⟩, rfl⟩
    exact ⟨_, hA, ((hG x).1 hx).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Sum.elim a (F a), ⟨(hG _).2 rfl, ha⟩, rfl⟩

theorem comap_eq_lem_17 (B : M.Sub κ) : (auxDef_11524 G B).1 = B.1.comap F := by
  ext x
  simp only [auxDef_11524, Sub.aux_iff_lem_1537, Submodule.mem_comap, Sub.aux_eq_lem_33, Submodule.mem_inf,
    Sub.aux_iff_lem_777]
  constructor
  · rintro ⟨z, ⟨hz, hB⟩, rfl⟩
    exact (hG z).1 hz ▸ hB
  · exact fun hx => ⟨Sum.elim x (F x), ⟨(hG _).2 rfl, hx⟩, rfl⟩
end

theorem aux_eq_lem_14983 (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (auxDef_12018 G A) = auxDef_12018 (φ.app _ G) (φ.app ι A) := by
  unfold auxDef_12018
  rw [φ.aux_sym_2216, Hom.aux_eq_lem_2067, φ.matrix_fld_24]

theorem aux_eq_lem_10687 (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (auxDef_11524 G B) = auxDef_11524 (φ.app _ G) (φ.app κ B) := by
  unfold auxDef_11524
  rw [φ.aux_sym_2216, Hom.aux_eq_lem_2067, φ.matrix_fld_24]

def finsetDef_260 (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => aux_sym_352 Γ (.inl i) (.inr i)

theorem AuxNs1349.aux_iff_lem_1924 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AuxNs1349 Γ f) (x) :
    x ∈ (finsetDef_260 ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  rw [finsetDef_260, Sub.eq_of_finset_lem_127, Submodule.mem_finsetInf, funext_iff]
  simp only [Finset.mem_univ, true_implies, h.aux_iff_lem_61]
  rfl

theorem aux_eq_lem_4569 (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (finsetDef_260 ι Γ) = finsetDef_260 ι (φ.app _ Γ) := by
  unfold finsetDef_260
  rw [Hom.eq_of_finset_lem_359]
  simp only [aux_eq_lem_9575]

def matrixFinsetDef_6 (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => aux_sym_352 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (aux_sym_10991 R Sum.inl) (Matrix.fromCols 0 (aux_sym_10991 R Prod.fst).transpose))

private theorem matrix_sum_eq_lem_16 (w : κ × ι → M.W) (k : κ) :
    aux_sym_47 M.W (aux_sym_10991 R (Prod.fst : κ × ι → κ)).transpose w k = ∑ i, w (k, i) := by
  classical
  simp [aux_sym_9294, Fintype.sum_prod_type_right, Matrix.transpose_apply, aux_sym_10991]

theorem sum_iff_of_linear_map_lem {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, AuxNs1349 (Γ k i) (f k i)) (x) :
    x ∈ (matrixFinsetDef_6 Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have hmem : ∀ z : ι ⊕ κ × ι → M.W, z ∈ (Finset.univ.inf fun p : κ × ι =>
      aux_sym_352 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).1 ↔
      ∀ p : κ × ι, z (.inr p) = f p.1 p.2 (z (.inl p.2)) := by
    intro z
    simp only [Sub.eq_of_finset_lem_127, Submodule.mem_finsetInf, Finset.mem_univ, true_implies]
    exact forall_congr' fun p => (h p.1 p.2).aux_iff_lem_61
  have hact : ∀ z : ι ⊕ κ × ι → M.W, aux_sym_47 M.W (Matrix.fromRows (aux_sym_10991 R Sum.inl)
      (Matrix.fromCols 0 (aux_sym_10991 R Prod.fst).transpose)) z =
      Sum.elim (fun i => z (.inl i)) fun k => ∑ i, z (.inr (k, i)) := by
    intro z
    rw [aux_sym_7577, aux_sym_573, aux_eq_lem_8387, aux_sym_2933, zero_add]
    congr 1
    funext k
    exact matrix_sum_eq_lem_16 _ k
  rw [matrixFinsetDef_6, Sub.aux_sym_206]
  simp only [hmem, hact]
  constructor
  · rintro ⟨z, hz, rfl⟩ k
    simp [hz]
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun p => rfl, ?_⟩
    ext (i | k)
    · rfl
    · simp [hx k]

theorem aux_lem_13187 {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    AuxNs1349 Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) :=
    A.aux_sym_254 (aux_sym_10991 R Sum.inr) ⊓ B.aux_sym_254 (aux_sym_10991 R Sum.inl - aux_sym_10991 R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x => by
    simp only [Γ, Sub.aux_eq_lem_33, Submodule.mem_inf, Sub.iff_of_matrix_lem, eq_of_matrix_lem_242, aux_eq_lem_8387]
  have hinf : A.1 ⊓ B.1 = ⊥ := by rw [← Sub.aux_eq_lem_33, h.inf_eq_bot, Sub.aux_eq_lem_65]
  have hsup : A.1 ⊔ B.1 = ⊤ := by rw [← Sub.aux_eq_lem_241, h.sup_eq_top, Sub.aux_eq_lem_252]
  have total : Γ.map (aux_sym_10991 R Sum.inl) = ⊤ := by
    refine Sub.ext fun w => iff_of_true ?_ (by simp)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : w ∈ A.1 ⊔ B.1)
    exact Sub.aux_iff_lem_1537.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.aux_sym_254 (aux_sym_10991 R Sum.inl) ⊥ = ⊥ := by
    refine Sub.ext fun x => ?_
    simp only [Sub.aux_eq_lem_33, Submodule.mem_inf, Sub.aux_iff_lem_777, mem, Sub.aux_eq_lem_65,
      Submodule.mem_bot]
    refine ⟨fun ⟨⟨ha, hb⟩, h0⟩ => ?_, fun hx => by simp [hx]⟩
    rw [h0, zero_sub, neg_mem_iff] at hb
    have h2 : x ∘ Sum.inr ∈ A.1 ⊓ B.1 := ⟨ha, hb⟩
    rw [hinf, Submodule.mem_bot] at h2
    ext (⟨⟩ | ⟨⟩)
    exacts [congrFun h0 (), congrFun h2 ()]
  obtain ⟨e, he⟩ := aux_exists_lem_576 total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end aux_sym_4249.AuxNs6161
