module
public import Proofs.Galois.GaloisNumberFieldMvpoly6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs5246
open aux_sym_4249 MvPolynomial aux_sym_5167.aux_sym_10678.Core

variable {γ Φ B : Type} {s A : ℕ}

def mvpolyRingHomAlgHomDef_4 (γ B : Type) (s A : ℕ) :
    MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ AuxNs2085 B s A × Bool)) ℤ :=
  (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ AuxNs2085 B s A × Bool)) ℤ).toRingHom

def auxDef_1356 (g : AuxNs2085 B s A) : MvPolynomial (γ ⊕ (Fin s ⊕ AuxNs2085 B s A × Bool)) ℤ :=
  X (.inr (.inr (g, false)))

def mvpolyDef_42 (g : AuxNs2085 B s A) : MvPolynomial (γ ⊕ (Fin s ⊕ AuxNs2085 B s A × Bool)) ℤ :=
  X (.inr (.inr (g, true)))

open Classical in
def mvpolyFinsetProdDef_3 [Fintype B] (E : ℕ) (f : AuxNs2085 B s A) :
    MvPolynomial (γ ⊕ (Fin s ⊕ AuxNs2085 B s A × Bool)) ℤ :=
  ∏ g ∈ Finset.univ.erase f, (auxDef_1356 g * mvpolyDef_42 g) ^ E

open Classical in
theorem mvpoly_prod_lem_7 [Fintype B] (E : ℕ) (f : AuxNs2085 B s A) :
    (auxDef_1356 f * mvpolyDef_42 f : MvPolynomial (γ ⊕ (Fin s ⊕ AuxNs2085 B s A × Bool)) ℤ) ^ E * mvpolyFinsetProdDef_3 E f =
      ∏ g, (auxDef_1356 g * mvpolyDef_42 g) ^ E := by
  unfold mvpolyFinsetProdDef_3
  exact Finset.mul_prod_erase _ (fun g => (auxDef_1356 g * mvpolyDef_42 g) ^ E) (Finset.mem_univ f)

def mvpolyProdDef_6 [Fintype B] (𝓜 : AuxNs400 γ s Φ B) (A l E : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ AuxNs2085 B s A × Bool)) ℤ :=
  mvpolyRingHomAlgHomDef_4 γ B s A 𝓜.dl ^ (l + 1) * ∏ g, (auxDef_1356 g * mvpolyDef_42 g) ^ E

def mvpolyDef_151 [Fintype B] (𝓜 : AuxNs400 γ s Φ B) (A l E : ℕ) (f : AuxNs2085 B s A) (j a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ AuxNs2085 B s A × Bool)) ℤ :=
  mvpolyRingHomAlgHomDef_4 γ B s A 𝓜.dl ^ (l + 1 - j) * mvpolyFinsetProdDef_3 E f * auxDef_1356 f ^ (E - a) * mvpolyDef_42 f ^ (E - b)

theorem aux_lem_19513 [Fintype B] (𝓜 : AuxNs400 γ s Φ B) (A l E : ℕ) (f : AuxNs2085 B s A) {j a b : ℕ}
    (hj : j ≤ l + 1) (ha : a ≤ E) (hb : b ≤ E) :
    mvpolyRingHomAlgHomDef_4 γ B s A 𝓜.dl ^ j * auxDef_1356 f ^ a * mvpolyDef_42 f ^ b * mvpolyDef_151 𝓜 A l E f j a b =
      mvpolyProdDef_6 𝓜 A l E := by
  rw [mvpolyProdDef_6, ← mvpoly_prod_lem_7 E f, mvpolyDef_151, mul_pow,
    ← pow_mul_pow_sub (mvpolyRingHomAlgHomDef_4 γ B s A 𝓜.dl) hj,
    ← pow_mul_pow_sub (auxDef_1356 f : MvPolynomial (γ ⊕ (Fin s ⊕ AuxNs2085 B s A × Bool)) ℤ) ha,
    ← pow_mul_pow_sub (mvpolyDef_42 f : MvPolynomial (γ ⊕ (Fin s ⊕ AuxNs2085 B s A × Bool)) ℤ) hb]
  ring

theorem eq_of_mvpoly_lem_215 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ AuxNs2085 B s A × Bool → S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aux_sym_3563 κ x (mvpolyRingHomAlgHomDef_4 γ B s A P) = aux_sym_3563 κ (fun i => x (.inl i)) P := by
  show eval₂ (Int.castRingHom S) (Sum.elim (fun g => (κ g : S)) x) (rename (Sum.map id Sum.inl) P) =
    eval₂ (Int.castRingHom S) (Sum.elim (fun g => (κ g : S)) fun i => x (.inl i)) P
  rw [eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem aux_eq_lem_2727 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ AuxNs2085 B s A × Bool → S)
    (g : AuxNs2085 B s A) : aux_sym_3563 κ x (auxDef_1356 g) = x (.inr (g, false)) :=
  eval₂_X _ _ _

theorem aux_eq_lem_3544 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ AuxNs2085 B s A × Bool → S)
    (g : AuxNs2085 B s A) : aux_sym_3563 κ x (mvpolyDef_42 g) = x (.inr (g, true)) :=
  eval₂_X _ _ _

section
variable {γ ι S : Type} [CommRing S] (κ : γ → ℤ) (x : ι → S) (Θ : S)

theorem eq_of_mvpoly_poly_lem_9 (a b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aux_sym_7206 κ x Θ (a * b) = aux_sym_7206 κ x Θ a * aux_sym_7206 κ x Θ b :=
  Polynomial.eval₂_mul _ _

theorem poly_eq_of_mvpoly_lem_28 (r : MvPolynomial (γ ⊕ ι) ℤ) : aux_sym_7206 κ x Θ (Polynomial.C r) = aux_sym_3563 κ x r :=
  Polynomial.eval₂_C _ _

theorem mvpoly_poly_eq_lem_99 : aux_sym_7206 κ x Θ (Polynomial.X : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) = Θ :=
  Polynomial.eval₂_X _ _

theorem eq_of_mvpoly_poly_lem_44 (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (n : ℕ) :
    aux_sym_7206 κ x Θ (a ^ n) = aux_sym_7206 κ x Θ a ^ n :=
  Polynomial.eval₂_pow _ _ _
end

theorem eq_of_mvpoly_poly_lem_59 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ AuxNs2085 B s A × Bool → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aux_sym_7206 κ x Θ (a.map (mvpolyRingHomAlgHomDef_4 γ B s A)) = aux_sym_7206 κ (fun i => x (.inl i)) Θ a := by
  unfold aux_sym_7206
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun P => eq_of_mvpoly_lem_215 κ x P

theorem AuxNs2085.aux_le_lem_3148 (f : AuxNs2085 B s A) (i : Fin s) : -(A : ℤ) ≤ f.aux_decl_961 i ∧ f.aux_decl_961 i ≤ A :=
  (f.2.2 i).2

theorem AuxNs2085.aux_le_lem_4225 (l c W : ℕ) (f : AuxNs2085 B s A) : f.sumDef_49 l c W ≤ W := by
  unfold AuxNs2085.sumDef_49
  split_ifs <;> omega

def polyDef_76 [Fintype B] (𝓜 : AuxNs400 γ s Φ B) (A l c W D₀ : ℕ) (aux_sym_4494 : AuxNs2085 B s A) :
    optionDef_135 γ Φ B s A where
  D := mvpolyProdDef_6 𝓜 A l (A + W + D₀ + 1)
  W := 𝓜.W.map (mvpolyRingHomAlgHomDef_4 γ B s A)
  y f := Sum.elim
    (fun a => Polynomial.C (mvpolyDef_151 𝓜 A l (A + W + D₀ + 1) f 1 0 0 * mvpolyDef_42 f) *
      (𝓜.el a).map (mvpolyRingHomAlgHomDef_4 γ B s A))
    (Sum.elim (fun _ => Polynomial.C (mvpolyProdDef_6 𝓜 A l (A + W + D₀ + 1) * mvpolyDef_42 f)) fun i =>
      Polynomial.C (mvpolyDef_151 𝓜 A l (A + W + D₀ + 1) f 1 (-(f.aux_decl_961 i + f.aux_decl_401)).toNat 0 *
        auxDef_1356 f ^ (f.aux_decl_961 i + f.aux_decl_401).toNat) * (𝓜.el (𝓜.inv (𝓜.fr f.1 i))).map (mvpolyRingHomAlgHomDef_4 γ B s A))
  be f := Polynomial.C (mvpolyDef_151 𝓜 A l (A + W + D₀ + 1) f l (f.sumDef_49 l c W) D₀) *
    (𝓜.el (𝓜.aux_sym_4184 f.1)).map (mvpolyRingHomAlgHomDef_4 γ B s A) ^ l
  aux_sym_5344 f o := o.elim 0 fun i => (𝓜.el (𝓜.fr f.1 i)).map (mvpolyRingHomAlgHomDef_4 γ B s A)
  aux_sym_7331 f o := o.elim Polynomial.X fun i => (𝓜.mp (𝓜.fr f.1 i)).map (mvpolyRingHomAlgHomDef_4 γ B s A)
  aux_sym_5578 f o := o.elim (Polynomial.C (mvpolyProdDef_6 𝓜 A l (A + W + D₀ + 1) * auxDef_1356 f)) fun i =>
    Polynomial.C (mvpolyDef_151 𝓜 A l (A + W + D₀ + 1) f 1 (f.aux_decl_961 i).toNat 0 * auxDef_1356 f ^ (-f.aux_decl_961 i).toNat) *
      Polynomial.X
  aux_sym_6848 f := !decide (f.2.1 = 0)
  inf := aux_sym_4494
  monic := ⟨𝓜.monic.1.map _, fun f o => by
    cases o with
    | none => exact Polynomial.monic_X
    | some i => exact (𝓜.monic.2 _).map _⟩

theorem aux_lem_32585 : auxDef_3416 := by
  intro γ Φ B _ s A l c W D₀ 𝓜 aux_sym_4494
  refine ⟨polyDef_76 𝓜 A l c W D₀ aux_sym_4494, rfl, ?_⟩
  unfold mvpolyPolyAlgHomDef_33
  dsimp only
  refine ⟨fun f => by simp [polyDef_76], rfl, fun f => ⟨rfl, rfl⟩, fun f i => ⟨rfl, rfl⟩,
    fun κ S _ x Θ => ⟨?_, fun f => ⟨fun a => ?_, ?_, fun i => ?_, ?_, ?_, fun i Ξ => ?_⟩⟩⟩
  · simp only [polyDef_76, mvpolyProdDef_6, map_mul, map_pow, map_prod, eq_of_mvpoly_lem_215, aux_eq_lem_2727, aux_eq_lem_3544,
      IsUnit.mul_iff, isUnit_pow_iff (by omega : l + 1 ≠ 0), isUnit_pow_iff (by omega : A + W + D₀ + 1 ≠ 0),
      IsUnit.prod_univ_iff, Prod.forall, Bool.forall_bool]
  · have h := congrArg (aux_sym_3563 κ x) (aux_lem_19513 𝓜 A l (A + W + D₀ + 1) f (j := 1) (a := 0) (b := 0)
      (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eq_of_mvpoly_lem_215, aux_eq_lem_2727, aux_eq_lem_3544] at h
    simp only [polyDef_76, Sum.elim_inl, eq_of_mvpoly_poly_lem_9, poly_eq_of_mvpoly_lem_28, eq_of_mvpoly_poly_lem_59, map_mul, aux_eq_lem_3544]
    linear_combination (x (.inr (f, true)) * aux_sym_7206 κ (fun i => x (.inl i)) Θ (𝓜.el a)) * h
  · simp only [polyDef_76, Sum.elim_inr, Sum.elim_inl, eq_of_mvpoly_poly_lem_9, poly_eq_of_mvpoly_lem_28, map_mul, aux_eq_lem_3544]
  · have he := f.aux_le_lem_3148 i
    have h := congrArg (aux_sym_3563 κ x) (aux_lem_19513 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (-(f.aux_decl_961 i + f.aux_decl_401)).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eq_of_mvpoly_lem_215, aux_eq_lem_2727, aux_eq_lem_3544] at h
    simp only [polyDef_76, Sum.elim_inr, eq_of_mvpoly_poly_lem_9, poly_eq_of_mvpoly_lem_28, eq_of_mvpoly_poly_lem_44, eq_of_mvpoly_poly_lem_59, map_mul, map_pow, aux_eq_lem_2727]
    linear_combination (x (.inr (f, false)) ^ (f.aux_decl_961 i + f.aux_decl_401).toNat *
      aux_sym_7206 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.inv (𝓜.fr f.1 i)))) * h
  · have hu := f.aux_le_lem_4225 l c W
    have h := congrArg (aux_sym_3563 κ x) (aux_lem_19513 𝓜 A l (A + W + D₀ + 1) f (j := l)
      (a := f.sumDef_49 l c W) (b := D₀) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eq_of_mvpoly_lem_215, aux_eq_lem_2727, aux_eq_lem_3544] at h
    simp only [polyDef_76, eq_of_mvpoly_poly_lem_9, poly_eq_of_mvpoly_lem_28, eq_of_mvpoly_poly_lem_44, eq_of_mvpoly_poly_lem_59]
    linear_combination (aux_sym_7206 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.aux_sym_4184 f.1)) ^ l) * h
  · simp only [polyDef_76, Option.elim, eq_of_mvpoly_poly_lem_9, poly_eq_of_mvpoly_lem_28, map_mul, aux_eq_lem_2727]
  · have he := f.aux_le_lem_3148 i
    have h := congrArg (aux_sym_3563 κ x) (aux_lem_19513 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (f.aux_decl_961 i).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eq_of_mvpoly_lem_215, aux_eq_lem_2727, aux_eq_lem_3544] at h
    simp only [polyDef_76, Option.elim, eq_of_mvpoly_poly_lem_9, poly_eq_of_mvpoly_lem_28, mvpoly_poly_eq_lem_99, eq_of_mvpoly_poly_lem_44, map_mul, map_pow, aux_eq_lem_2727]
    linear_combination (x (.inr (f, false)) ^ (-f.aux_decl_961 i).toNat * Ξ) * h

end aux_sym_5167.aux_sym_10678.AuxNs5246
