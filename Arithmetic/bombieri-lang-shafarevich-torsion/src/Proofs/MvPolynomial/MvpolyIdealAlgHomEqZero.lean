import Proofs.General.AuxDefs4
import Proofs.Derivation.DerivationMvpolyMatrixEq33

noncomputable section

open MvPolynomial aux_sym_4033

namespace aux_sym_7646.AuxNs2016
variable {E R : Type} [Field E] [Field R] [Algebra E R] {N : ℕ}

theorem aux_sym_9282 {n d : ℕ} {J : Type} [Fintype J] (o : AuxStruct3) {G : J → aux_sym_123 N E} {l : Fin N} {S : Fin n → Fin N} {x : Fin N → R} {D} (h : ∀ j, (G j).IsHomogeneous d)
    (P : aux_decl_954 G l S x D) : (∀ j, aeval x (G j) = 0) ∧ aux_sym_7508 (gen G) (algebraMap E R) x :=
  have z : ∀ j, aeval x (G j) = 0 := fun j => (P.aux_sym_7162.2 _ d (h j)).1 fun _ => ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨j, rfl⟩⟩
  ⟨z, ((o.gen N E J G).1 R _ x).1.2 ⟨P.aux_sym_7162.1, z⟩⟩

theorem aux_sym_8482 [CharZero E] (fr : aevalDef_27) (fb : aevalDef_33) {n d a b e e' : ℕ} {J : Type} [Fintype J] {G G' : J → aux_sym_123 N E} {l l' : Fin N}
    {S S' : Fin n → Fin N} {x x' : Fin N → R} {D D' γ γ'} (a0 : 0 < a) (aux_sym_3389 : 0 < b) (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (G' j).IsHomogeneous d)
    (P : aux_decl_954 G l S x D) (P' : aux_decl_954 G' l' S' x' D') (s : ringHomEvalDef_3 (N - (n + 1)) G) (c : AuxNs3658 n a b e (gen G) γ)
    (c' : AuxNs3658 n a b e' (gen G') γ') (j : R) (hj : ∀ O m g, aux_sym_9017.aux_sym_6738 D' O m g 1 → aux_sym_9017.aux_sym_6738 D O m (g * j ^ m) 1) : ∃ k₀, ∀ t ≥ k₀, ∀ f' : aux_sym_123 N E,
      f'.IsHomogeneous (b * t) → ∃ f : aux_sym_123 N E, f.IsHomogeneous (b * t) ∧
        aeval x f = aeval x' f' * (j ^ a * aeval x (aux_sym_9676 γ l S) / aeval x' (aux_sym_9676 γ' l' S')) ^ t := by
  obtain ⟨k₀, H⟩ := fb N n d E R J G l S x D h P a b e γ a0 aux_sym_3389 s c
  refine ⟨k₀, fun t ht f' hf => ?_⟩
  obtain ⟨f, h1, h2⟩ := H t ht _ fun O hO => hj O _ _ ((fr N n d E R J G' l' S' x' D' h' P' a b e' γ' c').1 t f' O hf hO.2)
  refine ⟨f, h1, ?_⟩
  rw [h2]
  ring

end aux_sym_7646.AuxNs2016

theorem aux_sym_7646.AuxNs2184 : AuxStruct3 → AuxStruct32 → derivationMatrixDetDef_2 → aevalDef_27 → aevalDef_33 → AuxNs324 := by
  intro o u cc fr fb s N n d a b k E R _ _ _ _ _ _ F F' l l' S S' x x' D D' δ a0 aux_sym_3389 g g' P P' z
  letI : Algebra k R := ((algebraMap E R).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E R := .of_algebraMap_eq fun _ => rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  obtain ⟨h, aux_sym_10448, e, γ, c⟩ := g.nice.1
  obtain ⟨h', aux_sym_8008, e', γ', c'⟩ := g'.nice.1
  obtain ⟨aux_sym_7014, aux_sym_9003⟩ := AuxNs2016.aux_sym_9282 o h P
  obtain ⟨aux_sym_619, aux_sym_6212⟩ := AuxNs2016.aux_sym_9282 o h' P'
  have n1 : aeval x (aux_sym_9676 γ l S) ≠ 0 := (cc N n a b e d E E R _ _ _ γ l S x D h c aux_sym_9003 P.one (fun i => (D i).map_algebraMap) P.frame.dual).1
  have aux_sym_6544 : aeval x' (aux_sym_9676 γ' l' S') ≠ 0 := (cc N n a b e' d E E R _ _ _ γ' l' S' x' D' h' c' aux_sym_6212 P'.one (fun i => (D' i).map_algebraMap) P'.frame.dual).1
  obtain ⟨j, aux_sym_3336, hj, hj'⟩ : ∃ j : R, j ≠ 0 ∧ (∀ O m g, aux_sym_9017.aux_sym_6738 D' O m g 1 → aux_sym_9017.aux_sym_6738 D O m (g * j ^ m) 1) ∧ ∀ O m g, aux_sym_9017.aux_sym_6738 D O m g 1 → aux_sym_9017.aux_sym_6738 D' O m (g * j⁻¹ ^ m) 1 := by
    obtain ⟨aux_sym_3336, hj⟩ := (u.aux_sym_7649 E R P.frame.fg (Fin n) _ P'.frame.tb).2 _ D P.frame
    exact ⟨_, aux_sym_3336, fun O m g ⟨w, h1, h2⟩ => ⟨w, h1, AuxNs2016.aux_lem_474 O (hj D' P'.frame w) h2⟩,
      fun O m g ⟨w, h1, h2⟩ => ⟨w, h1, AuxNs2016.aux_lem_474 O ((eq_inv_mul_iff_mul_eq₀ aux_sym_3336).2 (hj D' P'.frame w).symm) h2⟩⟩
  obtain ⟨k₁, H₁⟩ := AuxNs2016.aux_sym_8482 fr fb a0 aux_sym_3389 h h' P P' aux_sym_10448 c c' j hj
  obtain ⟨k₂, H₂⟩ := AuxNs2016.aux_sym_8482 fr fb a0 aux_sym_3389 h' h P' P aux_sym_8008 c' c j⁻¹ hj'
  obtain ⟨ε, -, hε⟩ := (o.aux_sym_6351 s N d).1
  have cf : ∀ (F : aux_sym_6570 s N E) β α, (aux_sym_6351 d (derivationCoeffSumDef δ F) β).coeff α = δ ((aux_sym_6351 d F β).coeff α) := fun F β α => by
    rw [hε, hε]
    exact AuxNs2016.co δ F _
  obtain ⟨D₁, h_step_41229⟩ := ((o.aux_sym_7306 k R).2.2 E).1 δ
  obtain ⟨D₂, hD, hS⟩ := AuxNs2016.aux_sym_35 h_step_41229 (x ∘ S) D P.frame.dual
  have hx : (fun i => D₂ (x i)) = 0 := by
    have t : (fun i => D₂ (x i)) ∈ aux_decl_207 (gen (aux_sym_6351 d F)) (algebraMap E R) x := ((((o.gen N E _ (aux_sym_6351 d F)).1 R _ x).2 aux_sym_9003).1 _).2 fun β => by
      have := AuxNs2016.aux_sym_1508 hD x (aux_sym_6351 d F β) 0 fun α => by rw [← cf, z, hε]; simp
      rw [aux_sym_7014, map_zero, map_zero, zero_add] at this
      exact this.symm
    obtain ⟨w, c₀, -, sp, -, v⟩ := c.2 R _ x aux_sym_9003.1 aux_sym_9003.2
    rw [← sp] at t
    refine AuxNs2016.aux_sym_1389 w (Fin.cons l S) (fun q => n1 <| (v l fun _ => Fin.cons l S).trans
      (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨0, a0⟩) q))) _ t fun j => Fin.cases ?_ (fun j => hS j) j
    exact (congrArg D₂ P.one).trans D₂.map_one_eq_zero
  obtain ⟨K, hK⟩ : ∃ K, b * (k₁ + k₂ + 2) = K + 2 := ⟨b * (k₁ + k₂ + 2) - 2, by
    have := Nat.le_mul_of_pos_left (k₁ + k₂ + 2) aux_sym_3389
    omega⟩
  have H₃ := H₁ (k₁ + k₂ + 2) (by omega)
  have H₄ := H₂ (k₁ + k₂ + 2) (by omega)
  rw [hK] at H₃ H₄
  rw [AuxNs2016.aux_decl_130] at H₄
  obtain ⟨μ, hμ⟩ := AuxNs2016.aux_sym_216 hD x x' (congrFun hx) K _ H₃ H₄ (pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ aux_sym_3336) n1) aux_sym_6544))
  choose q hq eq using hμ
  refine o.tangent s N n d a b k E F' δ g' ⟨K + 2, q, hq, fun i m m' => (P'.aux_sym_7162.2 _ _
    (((isHomogeneous_X_pow m' _).mul (hq i m)).sub ((isHomogeneous_X_pow m _).mul (hq i m')))).2 ?_, fun β m => (P'.aux_sym_7162.2 _ (K + 2 + d)
      ((IsHomogeneous.sum _ _ _ fun i _ => ?_).sub ((isHomogeneous_X_pow m _).mul (AuxNs2016.hom (cf F' β) (h' β))))).2
        (AuxNs2016.aux_decl_348 hD x' (h' β) (cf F' β) (aux_sym_619 β) m _ μ _ fun i => eq i m)⟩
  · simp only [map_sub, map_mul, map_pow, aeval_X, eq]
    ring
  · have := ((h' β).pderiv (i := i)).mul (hq i m)
    rwa [show d - 1 + (K + 2 + 1) = K + 2 + d by have := g'.pos; omega] at this
