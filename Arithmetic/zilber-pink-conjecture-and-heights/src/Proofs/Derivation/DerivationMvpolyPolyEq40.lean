import Proofs.NumberField.NumberFieldMvpolyMatrix120

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_7296
open Matrix aux_sym_6671.AuxNs6498 aux_sym_1752
open aux_sym_7961 (aux_sym_6279 aux_sym_5294 AuxNs199 aux_sym_10149 aux_sym_3254 aux_decl_296 aux_sym_5325 aux_sym_6682 auxDef_13077)
section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {N n : ℕ} (ψ : B →+* B')
theorem aux_eq_lem_15678 {ι : Type} [Fintype ι] (x : ι → B) (c : ι → aux_sym_5046 N B) : (∑ i, x i • c i).map ψ = ∑ i, ψ (x i) • (c i).map ψ := by
  ext a b; simp [Matrix.sum_apply]
theorem aux_eq_lem_10227 (L : MatrixSumStruct N) (x : aux_sym_3583 N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext a b; simp [ad, Matrix.sum_apply]
theorem aux_eq_lem_2050 (g : aux_sym_5046 N B) (x : aux_sym_3583 N B) : ψ ∘ (g *ᵥ x) = g.map ψ *ᵥ (ψ ∘ x) := funext fun i => ψ.map_mulVec g x i
theorem sum_eq_lem_42 {ι : Type} [Fintype ι] (c : Fin N → aux_sym_5046 N B) (z : ι → B) (x : ι → aux_sym_3583 N B) :
    aux_decl_296 c (∑ j, z j • x j) = ∑ j, z j • aux_decl_296 c (x j) := by
  simp only [aux_decl_296, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, Finset.smul_sum, smul_assoc]
  exact Finset.sum_comm
theorem aux_eq_lem_801 {c c' : Fin N → aux_sym_5046 N B} {g : aux_sym_5046 N B} (h : ∀ x, g * aux_decl_296 c x = aux_decl_296 c' (g *ᵥ x) * g) (x : aux_sym_3583 N B') :
    g.map ψ * aux_decl_296 (fun i => (c i).map ψ) x = aux_decl_296 (fun i => (c' i).map ψ) (g.map ψ *ᵥ x) * g.map ψ := by
  rw [show x = ∑ j, x j • ψ ∘ Pi.single j 1 by ext i; simp [Pi.single_apply, apply_ite ψ], mulVec_sum]
  simp only [mulVec_smul, sum_eq_lem_42, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← aux_eq_lem_2050]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := congrArg (·.map ψ) (h (Pi.single j 1))
  simp only [Matrix.map_mul, aux_decl_296, aux_eq_lem_15678] at this
  exact this
theorem aux_sym_386 (d : Derivation ℤ B' B') : aux_sym_1288 ψ (d.toLinearMap.toAddMonoidHom.comp ψ.toAddMonoidHom) := fun a b =>
  (congrArg d (map_mul ψ a b)).trans ((d.leibniz _ _).trans (congrArg _ (mul_comm _ _)))
theorem aux_sym_1285 [IsDomain B] [CharZero B] (d : Derivation ℤ B B) {r : B} (h : IsAlgebraic ℤ r) : d r = 0 := by
  obtain ⟨f, z, e⟩ := h
  induction k : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ m ih =>
  have o : f.natDegree ≠ 0 := fun o => z (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero o] at e ⊢
    rw [show f.coeff 0 = 0 by simpa using e, map_zero])
  have := d.comp_aeval_eq r f
  rw [e, map_zero, smul_eq_mul, zero_eq_mul] at this
  exact this.elim (fun w => ih _ (k ▸ Polynomial.natDegree_derivative_lt o) _
    (mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero o) w rfl) id
variable {s : AuxNs38} {P : aux_sym_6279 A s.N n} {φ : A →+* B} {g : aux_sym_5046 s.N B}
include ψ in
theorem aux_lem_27144 (h : aux_sym_3254 s B) : aux_sym_3254 s B' := ⟨map_ofNat ψ 2 ▸ h.1.map ψ, by
  rw [show aux_sym_9261 s.L B' = ψ.mapMatrix (aux_sym_9261 s.L B) from Matrix.ext fun _ _ => (map_intCast ψ _).symm, ← RingHom.map_det]
  exact h.2.map ψ⟩
theorem aux_lem_29650 (h : aux_sym_5294 P φ g) : aux_sym_5294 P (ψ.comp φ) (g.map ψ) := by
  refine ⟨h.1.map ψ.mapMatrix, fun x => (aux_eq_lem_801 ψ h.2.1 x).trans (congrArg (fun c => aux_decl_296 c _ * _) (funext fun i =>
    Matrix.ext fun _ _ => map_intCast ψ _)), ?_⟩
  have := congrArg (·.map ψ) h.2.2
  simp only [Matrix.map_mul, aux_sym_6279.ad, aux_decl_296, aux_eq_lem_15678, aux_sym_5325, diagonal_map (map_zero ψ), map_sub, map_natCast, map_one] at this
  exact this
theorem aux_lem_110 {𝒬} (h : AuxNs199 P 𝒬 φ g) : AuxNs199 P 𝒬 (ψ.comp φ) (g.map ψ) := ⟨aux_lem_29650 ψ h.1, fun Q m => by
  rw [← MvPolynomial.map_map, ← h.2 Q m, aux_sym_6682, aux_sym_6682, MvPolynomial.eval₂_comp_left]
  exact congrArg₂ (MvPolynomial.eval₂ · · Q) (RingHom.ext_int _ _) (funext fun i => by simp [mulVec, dotProduct])⟩
theorem aux_decl_406 (de : auxDef_13631) (e : aux_sym_10607 P.t) (o : P.AuxNs149) (d : Derivation ℤ B B) : P.aux_sym_7783 φ d :=
  ((de _ _ _ e).2 P.d fun i j => (o.dt i j).1).2 _ φ _ (aux_sym_386 φ d)
end
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {l N p M : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} {v : aux_sym_360 p} {R : Type} [CommRing R]
  (δ : W.AuxStruct249 v M R)
structure AuxStruct50 (d : Fin s.m → Derivation ℤ R R) (a : Fin s.m → aux_sym_3583 s.N R) : Prop where
  du : aux_sym_574 d (δ.φ ∘ (W.P δ.j).t) ∧ ∀ i j r, d i (d j r) = d j (d i r)
  ch : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e, aux_sym_1288 ψ e → (∀ r, e r = ∑ j, e (δ.φ ((W.P δ.j).t j)) * ψ (d j r)) ∧
    δ.g.map e + δ.g.map ψ * ∑ j, e (δ.φ ((W.P δ.j).t j)) • ((W.P δ.j).Γ j).map (ψ.comp δ.φ) =
      ad s.L B (∑ j, e (δ.φ ((W.P δ.j).t j)) • ψ ∘ a j) * δ.g.map ψ
  cn : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e b, aux_sym_10149 (W.P δ.j) (ψ.comp δ.φ) (δ.g.map ψ) e b ↔
    b = ∑ j, e (ψ (δ.φ ((W.P δ.j).t j))) • ψ ∘ a j
theorem aux_sym_363 (de : auxDef_13631) (co : auxDef_13077) (A : W.AuxNs5052 H N) : ∃ d a, AuxStruct50 δ d a := by
  obtain ⟨e, o, u, -⟩ := A.aux_sym_4369 δ.j
  obtain ⟨⟨d, h⟩, k⟩ := de _ _ _ δ.aux_sym_8744.1
  choose a ha _ using fun j => (co s _ _ _ δ.φ o (aux_lem_27144 δ.φ u) _ δ.iso.1).1 (d j) (aux_decl_406 de e o (d j))
  have ch : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e, aux_sym_1288 ψ e → δ.g.map e + δ.g.map ψ * ∑ j, e (δ.φ ((W.P δ.j).t j)) •
      ((W.P δ.j).Γ j).map (ψ.comp δ.φ) = ad s.L B (∑ j, e (δ.φ ((W.P δ.j).t j)) • ψ ∘ a j) * δ.g.map ψ := fun ψ e b => by
    rw [show δ.g.map e = ∑ j, e (δ.φ ((W.P δ.j).t j)) • (δ.g.map (d j)).map ψ from Matrix.ext fun x y =>
      ((Matrix.sum_apply _ _ _ _).trans ((k d h).2 _ ψ e b _).symm).symm]
    refine Eq.trans ?_ (congrArg (· * δ.g.map ψ) (sum_eq_lem_42 (fun i => (s.L.c i).map Int.cast) _ fun j => ψ ∘ a j).symm)
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (·.map ψ) (ha j).2
    simp only [aux_sym_6279.aux_sym_281, show ∀ i, d j (δ.φ _) = _ from h j, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Matrix.map_mul, Matrix.map_add _ (map_add ψ), aux_eq_lem_10227] at this
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact congrArg _ this
  exact ⟨d, a, ⟨h, (k d h).1⟩, fun ψ e b => ⟨(k d h).2 _ ψ e b, ch ψ e b⟩, fun ψ e' b =>
    have c : aux_sym_10149 (W.P δ.j) (ψ.comp δ.φ) (δ.g.map ψ) e' (∑ j, e' (ψ (δ.φ ((W.P δ.j).t j))) • ψ ∘ a j) := ⟨aux_decl_406 de e o e', ch ψ _ (aux_sym_386 ψ e')⟩
    ⟨fun w => ((co s _ _ _ (ψ.comp δ.φ) o (aux_lem_27144 (ψ.comp δ.φ) u) _ (aux_lem_29650 ψ δ.iso.1)).1 e' c.1).unique w c, fun w => w ▸ c⟩⟩
variable {δ} {d : Fin s.m → Derivation ℤ R R} {a₀ : Fin s.m → aux_sym_3583 s.N R}
theorem AuxStruct50.aux_sym_10975 [Fact p.Prime] (b : AuxStruct50 δ d a₀) {a : AuxStruct121 v C s M} {ι : R →+* a.R} (h : AuxNs346 a δ ι) (i : Fin s.m) :
    a.A i = ι ∘ a₀ i ∧ ∀ r, a.d i (ι r) = ι (d i r) := by
  have e : ∀ j, a.d i (ι (δ.φ ((W.P δ.j).t j))) = if i = j then 1 else 0 := fun j => (h.t j).1 ▸ a.dt i j
  exact ⟨((b.cn ι _ _).1 (h.t i).2).trans (by simp only [e]; simp), fun r => ((b.ch ι _ (aux_sym_386 ι (a.d i))).1 r).trans
    ((Finset.sum_congr rfl fun j _ => congrArg (· * _) (e j)).trans (by simp))⟩
theorem AuxStruct249.aux_sym_4369 (aux_sym_3994 : matrixRingHomDef_5) (A : W.AuxNs5052 H N) (δ : W.AuxStruct249 v M R) : δ.φ.Etale ∧ δ.lam.Etale ∧
    aux_sym_10607 (Subring.inclusion δ.aux_sym_8942.le ∘ (W.P δ.j).t) :=
  have k := (aux_sym_3994 _ _ _ (A.aux_sym_4369 δ.j).1).2.2.2.1
  have e := (k _ _).1.2 δ.aux_sym_8942.aux_sym_4369
  ⟨(k _ _).1.1 δ.aux_sym_8744.1, ((aux_sym_3994 _ _ _ e).2.2.2.1 _ _).1.1 δ.aux_sym_8744.1, e⟩

end aux_sym_6671.aux_sym_2206.aux_sym_7296
