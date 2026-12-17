module

public import Proofs.Measure.MeasureMatrixSubmodule6

@[expose] public section

open Matrix
noncomputable section
namespace aux_sym_4249.AuxNs4180

variable {R T : Type} [CommRing R] [Preorder T]

def auxDef_3397 {ν ν' : Type} (a' : ν' → T) (a : ν → T) (θ : Matrix ν' ν R) : Prop :=
  ∀ j' j, θ j' j ≠ 0 → a j ≤ a' j'

structure aux_decl_652 {W : Type} [AddCommGroup W] [Module R W] (U : T → Submodule R W) {ν μ : Type} [Fintype ν]
    [Fintype μ] (a : ν → T) (k : Matrix μ ν R) (y : ν → W) : Prop where
  mem : ∀ j, y j ∈ U (a j)
  ker : aux_sym_47 W k y = 0
  lift : ∀ {ν' : Type} [Fintype ν'] (a' : ν' → T) (z : ν' → W), (∀ j, z j ∈ U (a' j)) →
    ∃ θ : Matrix ν' ν R, auxDef_3397 a' a θ ∧ ∀ {σ : Type} (s : Matrix σ ν' R) (c : Matrix σ ν R),
      aux_sym_47 W s z = aux_sym_47 W c y → ∃ l : Matrix σ μ R, s * θ = c + l * k

variable (R T) in
abbrev AuxStruct27 : Type := ∀ x : (ℕ → T) × Submodule R (ℕ → R), (ℕ → R) ⧸ x.2

def aux_sym_277 {ν : Type} (a : ν → T) (t : T) : Submodule R (ν → R) where
  carrier := {u | ∀ n, ¬a n ≤ t → u n = 0}
  add_mem' hu aux_sym_6589 n h := by simp [hu n h, aux_sym_6589 n h]
  zero_mem' _ _ := rfl
  smul_mem' c u hu n h := by simp [hu n h]

variable (R) in
def submoduleDef_94 (t : T) : Submodule R (AuxStruct27 R T) := Submodule.pi Set.univ fun x => (aux_sym_277 x.1 t).map x.2.mkQ

theorem aux_iff_lem_1469 {t : T} {w : AuxStruct27 R T} : w ∈ submoduleDef_94 R t ↔ ∀ x, ∃ u ∈ aux_sym_277 (R := R) x.1 t, x.2.mkQ u = w x := by
  simp only [submoduleDef_94, Submodule.mem_pi, Set.mem_univ, forall_const, Submodule.mem_map]

theorem submodule_mono_lem : Monotone (submoduleDef_94 R : T → Submodule R (AuxStruct27 R T)) := fun _ _ h _ hw =>
  aux_iff_lem_1469.2 fun x =>
    let ⟨u, hu, e⟩ := aux_iff_lem_1469.1 hw x
    ⟨u, fun n hn => hu n fun h' => hn (h'.trans h), e⟩

theorem aux_eq_lem_3131 [OrderTop T] : submoduleDef_94 R (⊤ : T) = ⊤ := top_unique fun w _ =>
  aux_iff_lem_1469.2 fun x =>
    let ⟨u, e⟩ := x.2.mkQ_surjective (w x)
    ⟨u, fun _ hn => absurd le_top hn, e⟩

theorem of_matrix_submodule_lem_2 {W : Type} [AddCommGroup W] [Module R W] {U : T → Submodule R W} {ν μ : Type}
    [Fintype ν] [Fintype μ] [DecidableEq ν] {a : ν → T} {k : Matrix μ ν R} {y : ν → W} (hy : ∀ j, y j ∈ U (a j))
    (hk : aux_sym_47 W k y = 0) (φ : W →ₗ[R] (ν → R) ⧸ LinearMap.range k.vecMulLinear)
    (hφ : ∀ j, φ (y j) = Submodule.mkQ _ (Pi.single j 1))
    (hU : ∀ t, ∀ w ∈ U t, ∃ u ∈ aux_sym_277 (R := R) a t, Submodule.mkQ _ u = φ w) : aux_decl_652 U a k y := by
  refine ⟨hy, hk, fun a' z hz => ?_⟩
  choose θ hθ aux_sym_7857 using fun j => hU _ _ (hz j)
  refine ⟨of θ, fun j' j h => of_not_not fun h' => h (hθ j' j h'), fun {σ} s c h => ?_⟩
  have aux_sym_10077 : ∀ m, (s * of θ) m - c m ∈ LinearMap.range k.vecMulLinear := fun m => by
    have e := congrArg φ (congrFun h m)
    simp only [aux_sym_9294, map_sum, map_smul, ← aux_sym_7857, hφ] at e
    simp only [← map_smul, ← map_sum] at e
    have e₁ : (s * of θ) m = ∑ j', s m j' • θ j' := by
      ext j
      simp [mul_apply]
    have e₂ : c m = ∑ j, c m j • Pi.single j 1 := by
      ext j
      simp [Pi.single_apply]
    rw [← Submodule.Quotient.eq, e₁, e₂]
    exact e
  choose l hl using aux_sym_10077
  refine ⟨of l, Matrix.ext fun m j => ?_⟩
  have e := congrFun (hl m) j
  rw [Pi.sub_apply, eq_sub_iff_add_eq] at e
  rw [← e, add_comm]
  rfl

theorem aux_lem_9777 [OrderTop T] {ν μ : Type} [Fintype ν] [Fintype μ] (a : ν → T) (k : Matrix μ ν R) :
    ∃ y, aux_decl_652 (submoduleDef_94 R) a k y := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ν
  let S : Submodule R (ℕ → R) := (LinearMap.range k.vecMulLinear).comap (LinearMap.funLeft R R e)
  let x : (ℕ → T) × Submodule R (ℕ → R) := (Function.extend e a fun _ => ⊤, S)
  let inc : (ℕ → R) →ₗ[R] AuxStruct27 R T := LinearMap.single R (fun x : (ℕ → T) × Submodule R (ℕ → R) => (ℕ → R) ⧸ x.2) x ∘ₗ
    S.mkQ
  have h_step_3314 : ∀ u, inc u x = S.mkQ u := fun u => Pi.single_eq_same x _
  have h_step_25995 : ∀ u, ∀ x' ≠ x, inc u x' = 0 := fun u x' h =>
    Pi.single_eq_of_ne (M := fun x : (ℕ → T) × Submodule R (ℕ → R) => (ℕ → R) ⧸ x.2) h _
  have h_step_2330 : ∀ j, x.1 (e j) = a j := he.extend_apply a fun _ => ⊤
  have hbasis : ∀ j, LinearMap.funLeft R R e (Pi.single (e j) 1) = Pi.single j 1 := fun j => by
    ext i
    simp [LinearMap.funLeft_apply, Pi.single_apply, he.eq_iff]
  refine ⟨fun j => inc (Pi.single (e j) 1), of_matrix_submodule_lem_2 (fun j => aux_iff_lem_1469.2 fun x' => ?_) ?_
    (S.mapQ _ (LinearMap.funLeft R R e) le_rfl ∘ₗ LinearMap.proj x) (fun j => ?_) fun t w hw => ?_⟩
  · by_cases h : x' = x
    · subst h
      refine ⟨Pi.single (e j) 1, fun n hn => Pi.single_eq_of_ne ?_ _, (h_step_3314 _).symm⟩
      rintro rfl
      exact hn (h_step_2330 j).le
    · exact ⟨0, Submodule.zero_mem _, (map_zero _).trans (h_step_25995 _ _ h).symm⟩
  · funext m
    have hm : ∑ j, k m j • (Pi.single (e j) 1 : ℕ → R) ∈ S := by
      refine ⟨Pi.single m 1, ?_⟩
      simp only [map_sum, map_smul, hbasis]
      ext j
      simp [Pi.single_apply]
    simp only [aux_sym_9294, ← map_smul, ← map_sum, Pi.zero_apply]
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).2 hm, map_zero]
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, h_step_3314, ← hbasis]
    rfl
  · obtain ⟨u, hu, aux_sym_538⟩ := aux_iff_lem_1469.1 hw x
    refine ⟨u ∘ e, fun j hj => hu (e j) ?_, ?_⟩
    · rwa [h_step_2330]
    · rw [LinearMap.comp_apply, LinearMap.proj_apply, ← aux_sym_538]
      rfl

end aux_sym_4249.AuxNs4180
