module

public import Proofs.Measure.MeasureMatrixSubmoduleIff

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs6161
open AuxStruct26
universe u
variable {R : Type} [CommRing R] {M N : AuxStruct26.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def AuxNs1349 (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop := ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem AuxNs1349.aux_eq_lem_120 {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : AuxNs1349 Γ f) (h' : AuxNs1349 Δ f) : Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem AuxNs1349.aux_eq_lem_20 {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : AuxNs1349 Γ f) (h' : AuxNs1349 Γ g) : f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem AuxNs1349.aux_sym_134 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AuxNs1349 Γ f) : Γ.map (aux_sym_10991 R Sum.inl) = ⊤ :=
  top_unique fun y _ => Sub.aux_iff_lem_1537.2 ⟨Sum.elim y fun _ => f (y ()), (h _).2 rfl, rfl⟩

theorem AuxNs1349.aux_sym_227 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AuxNs1349 Γ f) :
    Γ ⊓ Sub.aux_sym_254 (aux_sym_10991 R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
  have left : x (.inl ()) = 0 := congrFun (Sub.aux_iff_lem_777.1 hx.2) ()
  have right : x (.inr ()) = 0 := by rw [(h x).1 hx.1, left, map_zero]
  funext k
  cases k
  exacts [left, right]

theorem aux_exists_lem_576 {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (aux_sym_10991 R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.aux_sym_254 (aux_sym_10991 R Sum.inl) ⊥ = ⊥) : ∃ f, AuxNs1349 Γ f := by
  let p : Γ.1 →ₗ[R] M.W := LinearMap.proj (Sum.inl ()) ∘ₗ Γ.1.subtype
  have inj : Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx =>
    Subtype.ext (single.le ⟨x.2, Sub.aux_iff_lem_777.2 (funext fun _ => hx)⟩)
  have surj : Function.Surjective p := fun w => by
    have mem : (fun _ => w) ∈ (Γ.map (aux_sym_10991 R Sum.inl)).1 := total.ge trivial
    obtain ⟨x, hx, e⟩ := Sub.aux_iff_lem_1537.1 mem
    exact ⟨⟨x, hx⟩, congrFun e ()⟩
  let e := LinearEquiv.ofBijective p ⟨inj, surj⟩
  refine ⟨LinearMap.proj (Sum.inr ()) ∘ₗ Γ.1.subtype ∘ₗ e.symm.toLinearMap, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact congrArg (fun y : Γ.1 => y.1 (.inr ())) (e.symm_apply_apply ⟨x, hx⟩).symm
  · refine Set.mem_of_eq_of_mem (funext fun k => ?_) (e.symm (x (.inl ()))).2
    cases k
    exacts [(e.apply_symm_apply _).symm, hx]

theorem AuxNs1349.aux_sym_387 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AuxNs1349 Γ f) (φ : M.Hom N) : ∃ g, AuxNs1349 (φ.app _ Γ) g :=
  aux_exists_lem_576 (by rw [← φ.aux_sym_2216, h.aux_sym_134, φ.aux_eq_lem_15408])
    (by rw [← φ.aux_sym_7875, ← φ.matrix_fld_24, ← φ.aux_eq_lem_2067, h.aux_sym_227, φ.aux_sym_7875])

def aux_sym_352 (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ := Γ.aux_sym_254 (aux_sym_10991 R (Sum.elim (fun _ => a) fun _ => b))

theorem AuxNs1349.aux_iff_lem_61 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AuxNs1349 Γ f) {a b : μ} {x} :
    x ∈ (aux_sym_352 Γ a b).1 ↔ x b = f (x a) := Sub.aux_iff_lem_777.trans (h _)

theorem aux_eq_lem_9575 (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (aux_sym_352 Γ a b) = aux_sym_352 (φ.app _ Γ) a b := φ.matrix_fld_24 _ Γ

def auxDef_7371 (M : AuxStruct26.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.aux_sym_254 (aux_sym_10991 R Sum.inr - r • aux_sym_10991 R Sum.inl) (⊥ : M.Sub Unit)

theorem alg_hom_lem_194 (r : R) : AuxNs1349 (auxDef_7371 M r) (algebraMap R (Module.End R M.W) r) := fun x => by
  rw [auxDef_7371, Sub.iff_of_matrix_lem, eq_of_matrix_lem_242, aux_eq_lem_12521, aux_eq_lem_8387, aux_eq_lem_8387, Sub.aux_eq_lem_65, Submodule.mem_bot,
    sub_eq_zero]
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem aux_eq_lem_16272 (φ : M.Hom N) (r : R) : φ.app _ (auxDef_7371 M r) = auxDef_7371 N r := by
  rw [auxDef_7371, φ.matrix_fld_24, φ.aux_sym_7875, auxDef_7371]

def auxDef_5851 (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (aux_sym_352 Δ (0 : Fin 3) 1 ⊓ aux_sym_352 Γ 1 2).map (aux_sym_10991 R (Sum.elim (fun _ => 0) fun _ => 2))

theorem AuxNs1349.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : AuxNs1349 Γ f) (hg : AuxNs1349 Δ g) :
    AuxNs1349 (auxDef_5851 Γ Δ) (f * g) := fun x => Sub.aux_iff_lem_1537.trans <| by
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact (hf.aux_iff_lem_61.1 h₂).trans (congrArg f (hg.aux_iff_lem_61.1 h₁))
  · intro hx
    refine ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], ⟨hg.aux_iff_lem_61.2 rfl, hf.aux_iff_lem_61.2 hx⟩, funext fun k => ?_⟩
    cases k <;> rfl

theorem aux_eq_lem_15173 (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (auxDef_5851 Γ Δ) = auxDef_5851 (φ.app _ Γ) (φ.app _ Δ) := by
  rw [auxDef_5851, φ.aux_sym_2216, φ.aux_eq_lem_2067, aux_eq_lem_9575, aux_eq_lem_9575, auxDef_5851]

def matrixDef_259 (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (aux_sym_352 Γ (0 : Fin 3) 1 ⊓ aux_sym_352 Δ 0 2).map
    (Matrix.fromRows (aux_sym_10991 R fun _ => 0) (aux_sym_10991 R (fun _ => 1) + aux_sym_10991 R fun _ => 2))

theorem AuxNs1349.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : AuxNs1349 Γ f) (hg : AuxNs1349 Δ g) :
    AuxNs1349 (matrixDef_259 Γ Δ) (f + g) := fun x => Sub.aux_sym_206.trans <| by
  simp only [aux_sym_7577, aux_eq_lem_4112, aux_eq_lem_8387]
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact congrArg₂ (· + ·) (hf.aux_iff_lem_61.1 h₁) (hg.aux_iff_lem_61.1 h₂)
  · intro hx
    refine ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], ⟨hf.aux_iff_lem_61.2 rfl, hg.aux_iff_lem_61.2 rfl⟩,
      funext fun k => ?_⟩
    cases k
    exacts [rfl, hx.symm]

theorem aux_eq_lem_15143 (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (matrixDef_259 Γ Δ) = matrixDef_259 (φ.app _ Γ) (φ.app _ Δ) := by
  rw [matrixDef_259, φ.aux_sym_2216, φ.aux_eq_lem_2067, aux_eq_lem_9575, aux_eq_lem_9575, matrixDef_259]

def auxDef_12018 (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ := (G ⊓ A.aux_sym_254 (aux_sym_10991 R Sum.inl)).map (aux_sym_10991 R Sum.inr)
def auxDef_11524 (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι := (G ⊓ B.aux_sym_254 (aux_sym_10991 R Sum.inr)).map (aux_sym_10991 R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem aux_eq_lem_4283 (A : M.Sub ι) : (auxDef_12018 G A).1 = A.1.map F := Submodule.ext fun y => Sub.aux_iff_lem_1537.trans
  ⟨fun ⟨x, hx, e⟩ => ⟨_, Sub.aux_iff_lem_777.1 hx.2, ((hG x).1 hx.1).symm.trans e⟩,
    fun ⟨x, hx, e⟩ => ⟨Sum.elim x y, ⟨(hG _).2 e.symm, Sub.aux_iff_lem_777.2 hx⟩, rfl⟩⟩

theorem comap_eq_lem_17 (B : M.Sub κ) : (auxDef_11524 G B).1 = B.1.comap F :=
  Submodule.ext fun y => Sub.aux_iff_lem_1537.trans
    ⟨by rintro ⟨x, hx, rfl⟩
        exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem ((hG x).1 hx.1).symm (Sub.aux_iff_lem_777.1 hx.2)),
      fun hy => ⟨Sum.elim y (F y), ⟨(hG _).2 rfl, Sub.aux_iff_lem_777.2 hy⟩, rfl⟩⟩
end

theorem aux_eq_lem_14983 (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (auxDef_12018 G A) = auxDef_12018 (φ.app _ G) (φ.app ι A) := by
  rw [auxDef_12018, φ.aux_sym_2216, φ.aux_eq_lem_2067, φ.matrix_fld_24, auxDef_12018]

theorem aux_eq_lem_10687 (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (auxDef_11524 G B) = auxDef_11524 (φ.app _ G) (φ.app κ B) := by
  rw [auxDef_11524, φ.aux_sym_2216, φ.aux_eq_lem_2067, φ.matrix_fld_24, auxDef_11524]

def finsetDef_260 (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => aux_sym_352 Γ (.inl i) (.inr i)

theorem AuxNs1349.aux_iff_lem_1924 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AuxNs1349 Γ f) (x) :
    x ∈ (finsetDef_260 ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  simp only [finsetDef_260, Sub.eq_of_finset_lem_127, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, h.aux_iff_lem_61]
  exact funext_iff.symm

theorem aux_eq_lem_4569 (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) : φ.app _ (finsetDef_260 ι Γ) = finsetDef_260 ι (φ.app _ Γ) := by
  simp only [finsetDef_260, φ.eq_of_finset_lem_359, aux_eq_lem_9575]

def matrixFinsetDef_6 (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => aux_sym_352 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (aux_sym_10991 R Sum.inl) (Matrix.fromCols 0 (aux_sym_10991 R Prod.fst).transpose))

theorem sum_iff_of_linear_map_lem {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, AuxNs1349 (Γ k i) (f k i)) (x) :
    x ∈ (matrixFinsetDef_6 Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have fibre : ∀ (z : κ × ι → M.W) k, aux_sym_47 M.W (aux_sym_10991 R Prod.fst).transpose z k = ∑ i, z (k, i) := fun z k => by
    classical
    simp [aux_sym_9294, aux_sym_10991, Fintype.sum_prod_type_right]
  simp only [matrixFinsetDef_6, Sub.aux_sym_206, Sub.eq_of_finset_lem_127, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    (h _ _).aux_iff_lem_61, aux_sym_7577, aux_sym_573, aux_sym_2933, zero_add, aux_eq_lem_8387]
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    exact (fibre _ k).trans (Finset.sum_congr rfl fun i _ => hy (k, i))
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun _ => rfl, funext fun k => ?_⟩
    cases k with
    | inl i => rfl
    | inr k => exact (fibre _ k).trans (hx k).symm

theorem aux_lem_13187 {A B : M.Sub Unit} (h : IsCompl A B) : ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    AuxNs1349 Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) := A.aux_sym_254 (aux_sym_10991 R Sum.inr) ⊓ B.aux_sym_254 (aux_sym_10991 R Sum.inl - aux_sym_10991 R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x =>
    and_congr Sub.aux_iff_lem_777 (by rw [SetLike.mem_coe, Sub.iff_of_matrix_lem, eq_of_matrix_lem_242, aux_eq_lem_8387, aux_eq_lem_8387])
  have total : Γ.map (aux_sym_10991 R Sum.inl) = ⊤ := top_unique fun y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top.ge hy)
    exact Sub.aux_iff_lem_1537.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.aux_sym_254 (aux_sym_10991 R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
    have left : x ∘ Sum.inl = 0 := Sub.aux_iff_lem_777.1 hx.2
    obtain ⟨ha, hb⟩ := (mem x).1 hx.1
    have right : x ∘ Sum.inr = 0 := h.inf_eq_bot.le ⟨ha, by simpa [left] using hb⟩
    funext k
    cases k
    exacts [congrFun left _, congrFun right _]
  obtain ⟨e, he⟩ := aux_exists_lem_576 total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end aux_sym_4249.AuxNs6161
