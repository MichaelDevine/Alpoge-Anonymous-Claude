module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs
public import Proofs.IntermediateField.IntermediateFieldPolyAlgHom8

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} (C : AuxNs3311 la X e)

omit C in
theorem alg_hom_of_poly_lem_5 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.aux_sym_354))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n p =>
    simp [← C_mul_X_pow_eq_monomial, aeval_map_algebraMap, aeval_algebraMap_apply]

theorem aux_lem_18760 (c : s.σ.Γ) : Transcendental X.F (C.aux_sym_10431 c) :=
  (C.aux_sym_4741 c).aux_lem_11925.transcendental

theorem alg_hom_eq_lem_191 (c : s.σ.Γ) :
    aux_sym_1376 X.aux_sym_354 (algebraMap X.K X.L (C.aux_sym_10431 c)) (algebraMap X.K X.L X.x) *
      algebraMap X.K X.L (aux_sym_1376 X.F X.x (C.aux_sym_10431 c)) = 1 := by
  have hx := alg_hom_lem_174 X.aux_sym_354 X.L X.transcendental
  have hu := alg_hom_lem_174 X.aux_sym_354 X.L (C.aux_lem_18760 c)
  rw [alg_hom_eq_lem_232 X.aux_sym_354 X.L X.transcendental, mul_comm, ← aux_eq_lem_9095 hx hu, aux_eq_lem_14274 hx]

theorem alg_hom_of_poly_lem_7 (c : s.σ.Γ) {k : ℕ} {w : X.K} {N : X.F[X][Y]}
    (hN : X.PolyStruct (C.aux_sym_10431 c) (C.aux_sym_2797 c) (C.G c) k w N) :
    aux_sym_10157 (algebraMap X.K X.L (C.aux_sym_10431 c)) (algebraMap X.K X.L (C.aux_sym_2797 c))
        ((C.G c).map (mapRingHom (algebraMap X.F X.aux_sym_354))) s.σ.auxDef_1669 k
        (N.map (mapRingHom (algebraMap X.F X.aux_sym_354))) =
      algebraMap X.K X.L w * aux_sym_1376 X.aux_sym_354 (algebraMap X.K X.L (C.aux_sym_10431 c)) (algebraMap X.K X.L X.x) ^ k := by
  obtain ⟨-, hP, -⟩ := (C.aux_sym_4741 c).aux_sym_356
  have h1 := congrArg (algebraMap X.K X.L) hN.eq
  have h2 := C.alg_hom_eq_lem_191 c
  have hP' : algebraMap X.K X.L (C.aux_sym_382 c) ≠ 0 := (_root_.map_ne_zero _).2 hP
  rw [aux_sym_10157, derivative_map, alg_hom_of_poly_lem_5, alg_hom_of_poly_lem_5,
    div_eq_iff (pow_ne_zero _ hP')]
  simp only [map_mul, map_pow] at h1
  have h3 : (aux_sym_1376 X.aux_sym_354 (algebraMap X.K X.L (C.aux_sym_10431 c)) (algebraMap X.K X.L X.x) *
      algebraMap X.K X.L (aux_sym_1376 X.F X.x (C.aux_sym_10431 c))) ^ k = 1 := by rw [h2, one_pow]
  have hn : s.σ.auxDef_1669 = 8 * s.σ.g - 8 := rfl
  rw [hn]
  linear_combination (-(algebraMap X.K X.L (aevalAeval (C.aux_sym_10431 c) (C.aux_sym_2797 c) N))) * h3 +
    aux_sym_1376 X.aux_sym_354 (algebraMap X.K X.L (C.aux_sym_10431 c)) (algebraMap X.K X.L X.x) ^ k * h1

omit C in
theorem alg_hom_eq_lem_202 (u : Fin 3 → X.K) :
    auxDef_2065 (fun j => algebraMap X.K X.L (u j)) = algebraMap X.K X.L (auxDef_2065 u) :=
  (map_div₀ _ _ _).symm

omit C in
theorem alg_hom_eq_lem_348 (u : Fin 3 → X.K) :
    auxDef_13601 (fun j => algebraMap X.K X.L (u j)) = algebraMap X.K X.L (auxDef_13601 u) :=
  (map_div₀ _ _ _).symm

theorem alg_hom_of_poly_lem_14 {Nf : s.σ.aux_sym_4509 → X.F[X][Y]} {W : s.σ.aux_sym_4509 → X.K} (u : s.σ.aux_sym_4509)
    (hN : X.PolyStruct (C.aux_sym_10431 s.σ.aux_decl_918) (C.aux_sym_2797 s.σ.aux_decl_918) (C.G s.σ.aux_decl_918) (s.σ.wt u) (W u)
      (Nf u)) :
    s.σ.auxDef_284 (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918)) (algebraMap X.K X.L (C.aux_sym_2797 s.σ.aux_decl_918))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.aux_sym_354)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.aux_sym_354))) u =
      algebraMap X.K X.L (W u) *
        aux_sym_1376 X.aux_sym_354 (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918)) (algebraMap X.K X.L X.x) ^ s.σ.wt u :=
  C.alg_hom_of_poly_lem_7 _ hN

theorem aux_decl_61 {Nf : s.σ.aux_sym_4509 → X.F[X][Y]} {W : s.σ.aux_sym_4509 → X.K} {t : X.F} (ht : t ≠ 0)
    (hW : ∀ u, W u ∈ X.aux_sym_4787 (s.σ.wt u))
    (hN : ∀ u, X.PolyStruct (C.aux_sym_10431 s.σ.aux_decl_918) (C.aux_sym_2797 s.σ.aux_decl_918) (C.G s.σ.aux_decl_918) (s.σ.wt u)
      (W u) (Nf u))
    (h_step_206 : ∀ c j, W (s.σ.s c j) = t • auxDef_11738 e (la c) j) :
    s.σ.AuxStruct20 (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918)) (algebraMap X.K X.L (C.aux_sym_2797 s.σ.aux_decl_918))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.aux_sym_354)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.aux_sym_354))) ∧
      (∀ c, s.σ.aux_sym_10431 (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918)) (algebraMap X.K X.L (C.aux_sym_2797 s.σ.aux_decl_918))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.aux_sym_354)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.aux_sym_354))) c = algebraMap X.K X.L (C.aux_sym_10431 c)) ∧
      ∀ c, s.σ.aux_sym_2797 (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918)) (algebraMap X.K X.L (C.aux_sym_2797 s.σ.aux_decl_918))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.aux_sym_354)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.aux_sym_354))) c = algebraMap X.K X.L (C.aux_sym_2797 c) := by
  have hu0 := C.aux_lem_18760 s.σ.aux_decl_918
  have h_step_16341 : ∀ c j, s.σ.auxDef_6814 (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918))
      (algebraMap X.K X.L (C.aux_sym_2797 s.σ.aux_decl_918)) (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.aux_sym_354)))
      (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.aux_sym_354))) c j =
      algebraMap X.F X.aux_sym_354 t • (algebraMap X.K X.L (auxDef_11738 e (la c) j) *
        aux_sym_1376 X.aux_sym_354 (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918)) (algebraMap X.K X.L X.x) ^ 4) := by
    intro c j
    have h := C.alg_hom_of_poly_lem_14 (s.σ.s c j) (hN (s.σ.s c j))
    rw [s.σ.aux_sym_8720 c j, h_step_206 c j] at h
    rw [AuxNs38.auxDef_6814, ← s.σ.aux_sym_8720 c j]
    refine h.trans ?_
    rw [s.σ.aux_sym_8720 c j, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply X.F X.aux_sym_354 X.L]
    ring
  have hmem : ∀ u, s.σ.auxDef_284 (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918))
      (algebraMap X.K X.L (C.aux_sym_2797 s.σ.aux_decl_918)) (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.aux_sym_354)))
      (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.aux_sym_354))) u ∈
      submoduleDef_147 X.aux_sym_354 (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918)) (s.σ.wt u) := by
    intro u
    rw [C.alg_hom_of_poly_lem_14 u (hN u), ← alg_hom_eq_lem_232 X.aux_sym_354 X.L hu0, ← map_pow, ← map_mul]
    exact (aux_iff_lem_2022 X.transcendental hu0).1 (hW u)
  have key := AuxNs38.aux_eq_lem_13776 (k := X.aux_sym_354) (K := X.L) (σ := s.σ) X.aux_sym_9579
    (alg_hom_lem_174 X.aux_sym_354 X.L X.transcendental) (s := fun c j => algebraMap X.K X.L (auxDef_11738 e (la c) j))
    (fun c => C.aux_sym_4741 c) (alg_hom_eq_lem_202 _).symm (alg_hom_eq_lem_348 _).symm
    ((_root_.map_ne_zero _).2 ht) h_step_16341 hmem
    (fun P => by simpa only [alg_hom_eq_lem_202, alg_hom_eq_lem_348] using C.covers P) (fun P => C.simple P)
  refine ⟨key.1, fun c => (key.2.1 c).trans (alg_hom_eq_lem_202 _), fun c => (key.2.2 c).trans (alg_hom_eq_lem_348 _)⟩

theorem of_poly_alg_hom_lem_11 {x' : s.σ.AuxInd2 → X.aux_sym_354}
    (hx : AuxNs38.AuxNs5939 x' (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918)) (algebraMap X.K X.L (C.aux_sym_2797 s.σ.aux_decl_918)))
    (hG : ∀ c, AuxNs38.aux_sym_4716 x' c = (C.G c).map (mapRingHom (algebraMap X.F X.aux_sym_354)))
    (hcx : ∀ c, s.σ.aux_sym_10431 (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918)) (algebraMap X.K X.L (C.aux_sym_2797 s.σ.aux_decl_918))
      (AuxNs38.aux_sym_4716 x') (AuxNs38.polyDef_198 x') c = algebraMap X.K X.L (C.aux_sym_10431 c))
    (h_step_52055 : ∀ c, s.σ.aux_sym_2797 (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918)) (algebraMap X.K X.L (C.aux_sym_2797 s.σ.aux_decl_918))
      (AuxNs38.aux_sym_4716 x') (AuxNs38.polyDef_198 x') c = algebraMap X.K X.L (C.aux_sym_2797 c))
    {u : s.σ.aux_sym_4509} {w : X.K} {Nf : X.F[X][Y]} (h_step_3933 : AuxNs38.polyDef_198 x' u = Nf.map (mapRingHom (algebraMap X.F X.aux_sym_354)))
    (hN : X.PolyStruct (C.aux_sym_10431 s.σ.aux_decl_918) (C.aux_sym_2797 s.σ.aux_decl_918) (C.G s.σ.aux_decl_918) (s.σ.wt u) w Nf)
    (c : s.σ.Γ) {M : X.F[X][Y]} (hM : AuxNs38.aux_sym_1845 x' c u = M.map (mapRingHom (algebraMap X.F X.aux_sym_354))) :
    aevalAeval (C.aux_sym_10431 c) (C.aux_sym_2797 c) M * aux_sym_1376 X.F X.x (C.aux_sym_10431 c) ^ s.σ.wt u =
      w * C.aux_sym_382 c ^ (s.σ.wt u * s.σ.auxDef_1669) := by
  have hns : s.σ.auxDef_284 (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918))
      (algebraMap X.K X.L (C.aux_sym_2797 s.σ.aux_decl_918)) (AuxNs38.aux_sym_4716 x') (AuxNs38.polyDef_198 x') u =
      algebraMap X.K X.L w *
        aux_sym_1376 X.aux_sym_354 (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918)) (algebraMap X.K X.L X.x) ^ s.σ.wt u := by
    simp only [AuxNs38.auxDef_284, AuxNs38.polyDef_167]
    rw [h_step_3933, hG]
    exact C.alg_hom_of_poly_lem_7 _ hN
  have h := hx.aux_sym_9804 c u
  rw [hns, hcx, h_step_52055, hM, hG, derivative_map, alg_hom_of_poly_lem_5, alg_hom_of_poly_lem_5] at h
  have hx0 := alg_hom_lem_174 X.aux_sym_354 X.L X.transcendental
  have hξ := alg_hom_lem_174 X.aux_sym_354 X.L (C.aux_lem_18760 s.σ.aux_decl_918)
  rw [aux_eq_lem_9095 hξ hx0 (algebraMap X.K X.L (C.aux_sym_10431 c)),
    ← alg_hom_eq_lem_232 X.aux_sym_354 X.L X.transcendental (C.aux_sym_10431 c)] at h
  have hδ : aux_sym_1376 X.aux_sym_354 (algebraMap X.K X.L (C.aux_sym_10431 s.σ.aux_decl_918)) (algebraMap X.K X.L X.x) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (C.alg_hom_eq_lem_191 s.σ.aux_decl_918)
  refine (algebraMap X.K X.L).injective ?_
  simp only [map_mul, map_pow]
  refine mul_left_cancel₀ (pow_ne_zero (s.σ.wt u) hδ) ?_
  linear_combination (-1 : X.L) * h

end AuxNs3311

end aux_sym_5167.aux_sym_3096
