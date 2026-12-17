import Proofs.Matrix.MatrixDetIdeal3
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealRingHom22
import Proofs.Matrix.MatrixIdealLocalRing15
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.X
open Matrix AuxStruct54 K aux_sym_6424 IsLocalRing MvPowerSeries
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121 Over)
section
variable {n l p : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] {X' Y G G₁ k : aux_sym_5046 n A}
end
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p}
theorem aux_lem_15317 (k : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 4)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) AuxStruct224) (aux_sym_1486 : powerSeriesIdealRingHomDef) (aux_sym_445 : idealRingHomDef_8) : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 5)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) AuxNs3644 := aux_sym_6671.aux_sym_4504.X.AuxNs3010.up ( (k.aux_decl_400 ((aux_exists_lem_541 aux_sym_445).aux_decl_400 (aux_exists_lem_541 (aux_lem_25084 aux_sym_1486)))).mono
  fun _ ⟨κ, ⟨_, v⟩, _, u⟩ => ⟨κ, aux_sym_1486, v, fun r N 𝔞 => let ⟨_, _, _, w, w', _, s, t, _⟩ := 𝔞.ok
    let ⟨h1, h2, h3, _⟩ := (u _ _ N _ _ _ κ.aux_sym_5994 s).2.2 1 _ _ _ _ r.aux_sym_9569.1 t; ⟨h1, h2 ▸ w, h3 ▸ w'⟩⟩)
variable {L L' N d : ℕ} {r : aux_sym_7723 e.toLoc} {𝔞 : aux_sym_7833 r N} {P P' Q Q' : aux_sym_3628 e}
namespace AuxNs3644
variable (κ : AuxNs3644 e)
include κ
section
variable {a : AuxStruct121 e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 L) {G k : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W)} {f : a.R →+* aux_sym_4890 1 e.W}
include ha
end
variable {a a' c : AuxStruct121 e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W}
theorem of_coprime_lem_18 (aux_sym_3553 : auxDef_7228 (rfl : ringHomDef_166 = AuxNs3010 (h_step_10426 := _) (Sₜ := _) _) e) (cp : L.Coprime p) (hc : c ∈ e.𝒜 _) {η g x'' E} (o : Over c a' η g 1)
    (w : c.aux_sym_7508 (e.ι.comp x'') Q.y E) (s : 𝔞.AuxNs57 a a' x (x''.comp η) P Q) : 𝔞.AuxNs57 a c x x'' P Q := by
  obtain ⟨ha, ha', aux_sym_8069, mQ, f, k, f', k', rfl, e', T, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have c1 := Nat.coprime_one_left p
  have aux_sym_2187 := dvd_mul_right 3 L
  have wn := of_ring_hom_lem_53 (κ.aux_sym_4114 r N 𝔞).1.wn.2 (r.φ₁ ^ N : _ →+* _)
  have aux_sym_849 := of_ring_hom_lem_209 F' constantCoeff (aux_eq_lem_13834 r)
  rw [e'] at aux_sym_849 W'
  obtain ⟨⟨f₁, k₁⟩, ⟨F₁, rfl, e₁⟩, -⟩ := κ.aux_sym_7575 (r := r) hc wn ((κ.aux_iff_lem_173 hc κ.aux_sym_5994 κ.aux_sym_3329 ha' c1 aux_lem_5485 o).2 aux_sym_849)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((κ.aux_sym_7575 ha' wn aux_sym_849).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨κ.aux_lem_7539 hc κ.pS (κ.aux_sym_7881 r) ha' c1 aux_lem_5485 o F₁, rfl, Matrix.map_mul.trans ((congrArg (· * _) e₁).trans
      ((mul_assoc _ _ _).trans ((congrArg _ (eq_of_ring_hom_lem_160 _)).trans (mul_one _))))⟩ ⟨F', e', rfl⟩)
  have pd := κ.aux_decl_266 r.aux_sym_3807.1
  obtain ⟨z, m, rfl⟩ := κ.aux_lem_15459 hc (x := r.ι.comp f₁) pd ha' o (t (.id _)).1
  obtain ⟨Y₁, t₁⟩ := κ.aux_exists_lem_380 hc pd m
  obtain rfl := κ.aux_eq_lem_14547 ha' pd (t (.id _)).1 (κ.aux_lem_24223 hc pd m ha' o t₁) t
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.aux_exists_lem_540 ha T.1 hs
  refine ⟨ha, hc, aux_sym_8069, mQ, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, e₁ ▸ aux_lem_4560 κ.aux_lem_226 aux_sym_2187 aux_sym_2187 o w W'⟩, z, Y₁, t₁,
    aux_sym_3553 L cp a ha _ _ _ (aux_sym_3807 r) N a' ha' c hc η g _ _ G₁ z _ o fr u (κ.aux_sym_297 hc w pd m) ?_⟩
  convert ψ using 1
  have i := eq_of_ring_hom_lem_79 (g := g) (r.ι.comp f₁)
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (eq_of_ring_hom_lem_160 (g := g) f₁), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g.1.map z * (Y₁ * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _))).symm
end AuxNs3644
end aux_sym_6671.aux_sym_4504.X
