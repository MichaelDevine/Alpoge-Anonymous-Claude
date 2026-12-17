import Proofs.NumberField.NumberFieldMvpolyMatrix120
import Proofs.NumberField.NumberFieldMvpolyMatrix121
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly143

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.AuxNs195
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 aux_sym_1752 IsLocalRing
open Subring (inclusion)
open aux_sym_7961 (AuxNs199 aux_sym_10149)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} {p : ℕ} [hp : Fact p.Prime] {v : aux_sym_360 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.AuxStruct249 v M R} {δ' : W.AuxStruct249 v M' R'} {a : AuxStruct121 v C s M} {b : AuxStruct121 v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : aux_sym_3583 D.n ℝ} {α : aux_sym_5046 D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem aux_sym_208 (h : AuxNs346 a δ ι) : a ∈ W.auxDef_38 v M := ⟨R, _, δ, ι, h⟩
theorem aux_sym_4421 (h : AuxNs346 a δ ι) {x} (t : a.aux_sym_7508 x y E) : δ.aux_sym_6738 (x.comp ι) y := ((h.on _ _ _).1 t).1
theorem exists_of_ring_hom_lem_6 (h : AuxNs346 a δ ι) {x : a.R →+* v.V} (t : δ.aux_sym_6738 (x.comp ι) y) : ∃ E, a.aux_sym_7508 x y E := ⟨_, (h.on _ _ _).2 ⟨t, rfl⟩⟩
theorem lift (aux_sym_7045 : auxDef_13510) (h : AuxNs346 a δ ι) {T : Type} [CommRing T] (c : aux_sym_1951 p T) (f : R →+* T) : ∃! f' : a.R →+* T, f'.comp ι = f :=
  ((aux_sym_7045 p _ R _ hp.out δ.aux_sym_8744).2 _ ι h.cp).2.2.2.2.1 T f c
theorem aux_sym_1952 (aux_sym_7045 : auxDef_13510) (h : AuxNs346 a δ ι) {T : Type} [CommRing T] (c : aux_sym_1951 p T) {f f' : a.R →+* T} (e : f.comp ι = f'.comp ι) : f = f' :=
  (lift aux_sym_7045 h c _).unique e rfl
theorem on (aux_sym_7045 : auxDef_13510) (P : W.AuxNs635 N v) (h : AuxNs346 a δ ι) {x₀} (t : δ.aux_sym_6738 x₀ y) : ∃ x, x.comp ι = x₀ ∧ ∃ E, a.aux_sym_7508 x y E := by
  obtain ⟨x, rfl, -⟩ := lift aux_sym_7045 h P.pr.2.2.1 x₀
  exact ⟨x, rfl, exists_of_ring_hom_lem_6 h t⟩
omit hp in
def push (δ : W.AuxStruct249 v M R) (η : R →+* R') (aux_sym_8744 : AuxStruct114 p (η ∘ δ.φ ∘ (W.P δ.j).t)) (x : R' →+* v.V) (t : δ.aux_sym_6738 (x.comp η) y) : W.AuxStruct249 v M R' :=
  ⟨δ.j, δ.S, δ.aux_sym_8942, δ.aux_sym_1175, η.comp δ.lam, δ.g.map η, aux_sym_8744, aux_sym_7961.of_mvpoly_ring_hom_lem_17 δ.iso η, x, y, t⟩
omit hp in
theorem le_of_subring_lem_2 {O} {S T : Subring W.F} (o : W.AuxNs231 O M i S) (z : W.aux_sym_5530 (W.Z O i) ≤ T) (l : S ≤ W.aux_sym_5530 T) : S ≤ T := by
  obtain ⟨-, -, k, -, aux_sym_5270, aux_sym_5736, op⟩ := o
  obtain ⟨n, u⟩ := op 1 (one_mem _)
  have := aux_lem_21902 (z (IsIntegral.of_pow n.succ_pos (mul_one (k ^ (n + 1)) ▸ u)))
    (aux_le_lem_3048 (sup_le l ((le_sup_left.trans (aux_le_lem_7668.trans z)).trans aux_le_lem_7668)) aux_sym_5736)
  exact fun a m => (op a m).elim fun _ u => aux_mem_lem_1713 aux_sym_5270 this (z u)
omit hp in
theorem le_of_ring_hom_subring_lem {S : Subring W.F} {ε : S →+* v.V} (t : W.aux_sym_3628 y (aux_sym_5049 v ε)) : S ≤ W.aux_sym_5849 y v.V.toSubring := fun a m =>
  (aux_iff_lem_1181 t.aux_sym_208).2 ⟨_, (ε _).2, t ⟨a, m⟩⟩
omit hp in
theorem aux_sym_7649 (aux_sym_9403 : powerSeriesRingHomComplexDef) {𝒢} (ok : W.ringHomDef_64 N 𝒢) (ε : W.S j →+* v.V) : ∃ (R : Type) (_ : CommRing R) (φ : W.S j →+* R) (g : aux_sym_5046 s.N R)
    (x : R →+* v.V), φ.Etale ∧ AuxNs199 (W.P j) W.𝒬 φ g ∧ x.comp φ = ε := by
  haveI := of_complex_lem_802 v.V
  obtain ⟨a, -, φ, g, z, h, e⟩ := ok.2.2 j _ ((residue v.V).comp ε)
  obtain ⟨x, u, -⟩ := (aux_sym_9403 _ _ φ h.aux_sym_4369.1).1 v.V ε z e
  exact ⟨_, _, φ, g, x, h.aux_sym_4369.1, h.aux_sym_4369.2, u.1⟩
theorem aux_sym_1175 (P : W.AuxNs635 N v) (c : M.Coprime p) : AuxNs1460 (3 * M) ∧ (3 * M).Coprime p :=
  ⟨⟨Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => hp.out.ne_one (by simpa [e] using c)), dvd_mul_right _ _⟩,
    .mul_left ((hp.out.coprime_iff_not_dvd.2 fun u => P.pr.2.1 (u.mul_right N)).symm) c⟩
variable (A : W.AuxNs5052 H N)
include A
omit hp
theorem aux_le_lem_10236 (m : y ∈ D.X) {O} : aux_sym_2745 W.F O ≤ W.aux_sym_5849 y O := aux_le_lem_7038 fun c u => (aux_iff_lem_1181 m).2 ⟨_, u, A.aux_lem_23390 m c⟩
theorem aux_le_lem_1590 (c : AuxStruct76 v C i y) : W.aux_sym_5530 (W.Z v.V.toSubring i) ≤ W.aux_sym_5849 y v.V.toSubring := fun a m =>
  have e := aux_lem_15961 c.1 ⟨a, ((A.reg y c.1 i).1 c.2.1).2 (aux_le_lem_8333 (le_of_subring_complex_lem_2 le_top) m)⟩
  (aux_iff_lem_1181 c.1).2 ⟨_, e.int (fun _ u => (aux_iff_lem_1181 c.1).1 (aux_sym_3820 (aux_le_lem_10236 A c.1) (fun l => (aux_iff_lem_1181 c.1).2 ⟨_, c.2.2.1 l, A.aux_lem_22957 c.1 c.2.1 l⟩) u)) m, e⟩
theorem aux_lem_12338 (aux_sym_3403 : matrixRingHomDef_5) (δ : W.AuxStruct249 v M R) : δ.φ.Etale := ((aux_sym_3403 _ _ _ (A.aux_sym_4369 δ.j).1).2.2.2.1 R δ.φ).1.1 δ.aux_sym_8744.1
theorem aux_lem_9502 (aux_sym_3403 : matrixRingHomDef_5) (δ : W.AuxStruct249 v M R) : δ.lam.Etale :=
  ((aux_sym_3403 _ _ _ (((aux_sym_3403 _ _ _ (A.aux_sym_4369 δ.j).1).2.2.2.1 _ _).1.2 δ.aux_sym_8942.aux_sym_4369)).2.2.2.1 R δ.lam).1.1 δ.aux_sym_8744.1
theorem eq_of_ring_hom_complex_lem_80 {ε : W.S j →+* ℂ} (t : W.aux_sym_3628 y ε) {l} {c : W.S j} (e : c.1 = W.f (W.i j) l) : ε c = C.θ 3 y l / C.θ 3 y (W.i j) :=
  (t c).aux_lem_361 (e ▸ A.aux_lem_22957 t.aux_sym_208 (A.aux_ne_zero_lem_1060 t.aux_sym_208 t.le) l)
theorem mem_of_subring_lem_27 (T : Subring (W.S j)) (k : ∀ a, ⟨_, A.aux_mem_lem_64 a⟩ ∈ T) (f : ∀ l, ⟨_, A.aux_mem_lem_1739 l⟩ ∈ T)
    (u : ∀ a ∈ T, ∀ b, a * b = 1 → a = N ∨ a = ⟨_, A.aux_mem_lem_1720 j⟩ → b ∈ T) (a : W.S j) : a ∈ T := by
  have k' : ∀ a, W.κ a ∈ T.map (W.S j).subtype := fun a => ⟨_, k a, rfl⟩
  have f' : ∀ l, W.f (W.i j) l ∈ T.map (W.S j).subtype := fun l => ⟨_, f l, rfl⟩
  obtain ⟨c, m, e⟩ := aux_lem_80 k' f' (W.U j)
  obtain rfl : c = ⟨_, A.aux_mem_lem_1720 j⟩ := Subtype.ext e
  obtain ⟨c, m, e⟩ := A.aux_sym_9409.2 ⟨⟨k', f'⟩, ⟨⟨_, (A.aux_sym_9409.1 le_rfl).2.1⟩, u N (natCast_mem _ _) _
    (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (.inl rfl), rfl⟩, ⟨_, (A.aux_sym_9409.1 le_rfl).2.2⟩,
    u _ m _ (Subtype.ext (mul_inv_cancel₀ (A.gen j).2.1)) (.inr rfl), rfl⟩ a.2
  exact Subtype.ext e ▸ m
variable (P : W.AuxNs635 N v)
include P
theorem aux_sym_8706 (c : 𝓞 K) : ∃ z : ℤ, ∀ y (w : v.V), W.aux_sym_9184 y (W.κ c) w → (p : v.V) ∣ w - z := by
  by_cases m : ((c : K) : ℂ) ∈ v.V
  · obtain ⟨z, u⟩ := P.pr.2.2.2 _ (c : K).2 m
    exact ⟨z, fun y w e => ⟨⟨_, u⟩, Subtype.ext ((congrArg (· - (z : ℂ)) (e.aux_lem_361 (A.aux_lem_10138 e.1 c))).trans
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)).symm)⟩⟩
  · exact ⟨0, fun y w e => (m (e.aux_lem_361 (A.aux_lem_10138 e.1 c) ▸ w.2)).elim⟩
include hp
theorem mk (aux_sym_7045 : auxDef_13510) (aux_sym_1018 : ringHomDef_87) (δ : W.AuxStruct249 v M R) : ∃ a ι, AuxNs346 a δ ι := by
  obtain ⟨Q, _, ι, c⟩ := (aux_sym_7045 p _ R _ hp.out δ.aux_sym_8744).1
  obtain ⟨a, e, h⟩ := aux_sym_1018 _ _ _ _ W _ H _ A p v P M R δ Q ι c
  exact ⟨a, _, h⟩
theorem eq_of_ring_hom_lem_27 (aux_sym_7045 : auxDef_13510) (aux_sym_7916 : ringHomDef_51) (h : AuxNs346 a δ ι) (h' : AuxNs346 b δ' ι') {h_step_565} (m : δ.aux_sym_328 δ' α h_step_565) {x : a.R →+* v.V} {x' : b.R →+* v.V}
    (e : (x.comp ι).comp h_step_565 = x'.comp ι') : ∃ η c, x.comp η = x' ∧ Over a b η c α := by
  obtain ⟨⟨η, u, -⟩, k⟩ := aux_sym_7916 _ _ _ _ W _ H _ A p v P M R δ a ι h M' R' δ' b ι' h_step_565 h'
  obtain ⟨c, o⟩ := (k η u).1 α m
  exact ⟨η, c, aux_sym_1952 aux_sym_7045 h' P.pr.2.2.1 (by rw [RingHom.comp_assoc, u]; exact e), o⟩
theorem aux_sym_1626 (aux_sym_7916 : ringHomDef_51) (h : AuxNs346 a δ ι) (h' : AuxNs346 b δ' ι') {h_step_565} (m : δ.aux_sym_10453 δ' h_step_565) (k : ∀ x y, δ.aux_sym_6738 x y → δ'.aux_sym_6738 (x.comp h_step_565) y)
    {η : b.R →+* a.R} (e : η.comp ι' = ι.comp h_step_565) : aux_sym_7859 a b η :=
  ((aux_sym_7916 _ _ _ _ W _ H _ A p v P M R δ a ι h M' R' δ' b ι' h_step_565 h').2 η e).2 m k

end aux_sym_6671.aux_sym_2206.AuxNs195
