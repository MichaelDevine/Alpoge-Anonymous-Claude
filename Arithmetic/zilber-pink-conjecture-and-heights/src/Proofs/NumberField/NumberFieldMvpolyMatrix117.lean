import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.Prime.PrimeMod18

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2206
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 aux_sym_1752
open aux_sym_7961 (AuxNs199)
open Subring (inclusion)
theorem aux_lem_15261 {σ B : Type} [CommRing B] {ρ : σ → B} {a : B} {R R'} (h : aux_sym_4729.C.aux_sym_10005 R ρ a) (l : R ≤ R') : aux_sym_4729.C.aux_sym_10005 R' ρ a :=
  h.imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).trans (Int.ofNat_le.2 l)⟩, p.2⟩
theorem aux_lem_17158 {D : AuxStruct54} {C : D.AuxNs171} {s K N R R'} {a : DerivationMatrixDetStruct C s K N} (h : aux_sym_4729.C.AuxNs2430 R a) (l : R ≤ R') : aux_sym_4729.C.AuxNs2430 R' a :=
  let ⟨n, υ, ζ, p, q, u, v, w⟩ := h
  ⟨n, υ, ζ, ⟨p.1.trans l, p.2.1, aux_sym_4729.K.P.aux_lem_13039 p.2.2 l⟩, ⟨aux_sym_4729.AuxNs924.aux_sym_8505 q.1 l, q.2⟩, aux_lem_15261 u l, fun i => aux_lem_15261 (v i) l,
    fun b => ⟨(w b).1, fun i => aux_lem_15261 ((w b).2.1 i) l, fun i => aux_lem_15261 ((w b).2.2 i) l⟩⟩
theorem aux_lem_11797 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (c1 : AuxNs335) (c2 : aux_sym_2246) (aux_sym_10146 : aux_sym_6164) (aux_sym_10046 : aux_sym_8862) (aux_sym_4544 : aux_sym_11020) (aux_sym_6327 : aux_sym_10324) (aux_sym_6317 : aux_sym_6541) (aux_sym_4986 : aux_sym_2359)
    (aux_sym_9575 : AuxNs4347) (inj : AuxNs64.auxDef_3965) (aux_sym_8265 : aux_sym_4729.C.auxDef_3671) (aux_sym_5926 : aux_sym_4729.M.aux_sym_9571 (fun R => ℱ (ℱ R)) S) : aux_sym_4729.M.auxDef_4949 (aux_sym_4729.aux_sym_8270 ℱ) S := fun D 𝔱 T o m x R aux_sym_490 z₀ xs ε li => by
  obtain ⟨s, l, H, μ, N₀, K, W, sh, sz, h1, h2, A, g, aux_sym_3262, h⟩ := aux_sym_5926 D 𝔱 T o m x R aux_sym_490 z₀ xs ε li
  obtain ⟨𝒢, ok, G, pr⟩ := aux_sym_8265 _ _ _ _ W _ H _ A _ sz.2.2.2 g
  refine ⟨s, l, H, μ, N₀, K, 𝒢, sh, ⟨aux_sym_4729.M.aux_lem_20038 sz.1 (aux_sym_10862.aux_sym_4537 2), sz.2.1.trans (aux_sym_10862.aux_sym_4537 2), sz.2.2.1.trans (aux_sym_4729.M.aux_le_lem_9066 (aux_sym_10862.aux_sym_4537 2)),
    fun a k => aux_lem_17158 (pr a k) (aux_sym_10862.aux_sym_4537 2)⟩, A.fin.2.2.1, h1, h2, G, fun p hp n v r m₀ δ aux_sym_10943 => ⟨W.auxDef_38 v, ?_⟩⟩
  have h := h p hp.out n v r m₀ δ aux_sym_10943
  obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩ := c1 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := c2 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨d1, d2, d3, aux_sym_5663, aux_sym_6133⟩ := aux_sym_10146 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨e1, e2, aux_sym_7858⟩ := aux_sym_10046 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨f1, f2⟩ := aux_sym_9575 _ _ _ _ W _ H _ A p v h T o m _ _ _ _ aux_sym_3262 ε.symm.surjective aux_sym_10943.aux_sym_9828.dense.1 fun y I τ c i =>
    ((inj T m _ p aux_sym_10943.aux_sym_1171.aux_sym_1573 y).2 I τ c ⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩).1
  exact { aux_sym_4418 := f1, exp := f2, all := a1, dom := a2, aux_sym_5807 := a3, aux_sym_7062 := aux_sym_6438, aux_sym_9570 := aux_sym_6135, sg := aux_sym_1912, fld_331 := a7, loc := aux_sym_8407, aux_sym_7911 := aux_sym_6691, fld_509 := aux_sym_5404, eta := aux_sym_9087
          cover := d1, fin := d2, aux_sym_6318 := d3, up := aux_sym_5663, meet := aux_sym_6133, aux_sym_10587 := e1, aux_sym_3869 := e2, aux_sym_8474 := aux_sym_7858
          fn := aux_sym_4544 _ _ _ _ W _ H _ A p v h 𝒢 ok, tg := aux_sym_6327 _ _ _ _ W _ H _ A p v h 𝒢 ok
          fld_1698 := aux_sym_6317 _ _ _ _ W _ H _ A p v h _ _ _ _ aux_sym_10943.aux_sym_9828.aux_sym_5807, ring_hom_fld_7 := aux_sym_4986 _ _ _ _ W _ H _ A p v h T o m _ aux_sym_3262 }
end aux_sym_6671.aux_sym_2206
namespace aux_sym_6671.AuxNs3532
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs6498 aux_sym_6671.aux_sym_3000
theorem aux_mem_lem_2202 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_1168 : aux_sym_10087) (aux_sym_7086 : aux_sym_4729.M.AuxNs3205 ℱ S) (aux_sym_8675 : aux_sym_4729.M.complexDef_243 ℱ S) (sp : aux_sym_4729.M.auxDef_1078 ℱ S) (aux_sym_1952 : aux_sym_4729.M.aux_sym_9228 ℱ S) (aux_sym_425 : aux_sym_4729.M.auxDef_4949 ℱ S) (phi : aux_sym_4729.M.auxDef_5472 ℱ S) :
    aux_sym_4729.M.auxDef_229 (aux_sym_4729.aux_sym_8270 ℱ) S fun b 𝒢 => ∀ g ∈ 𝒢, aux_sym_4729.C.AuxNs2430 b g := fun D c 𝔱 m₀ R aux_sym_490 h₀ _ => by
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  obtain ⟨T, o, m, z₀, wt, ε, a, ha⟩ := aux_sym_7086 D 3 R aux_sym_490.1 aux_sym_4729.M.aux_sym_862
  obtain ⟨x, rfl, xs⟩ := (aux_sym_8675 D _ 3 T o m _ z₀).1 c (aux_sym_1168 D c 𝔱 aux_sym_490.2.1).1 (aux_sym_4729.M.aux_lem_25768 aux_sym_490.2.2.1)
  obtain ⟨r, _, r1, r2, h1⟩ := sp D 𝔱 T o m x _ aux_sym_490.up z₀.up xs m₀ h₀ (by omega)
  have h3 := aux_sym_1952 D _ 𝔱 3 T o m _ aux_sym_490.up z₀ rfl
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, sh, ⟨s1, _, aux_sym_7098, aux_sym_9858⟩, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7, h2⟩ := aux_sym_425 D 𝔱 T o m x (ℱ (ℱ (ℱ (ℱ R)))) aux_sym_490.up z₀.up xs.up ε ⟨wt, a, ha⟩
  have h4 := phi D 𝔱 T o m x _ aux_sym_490.up z₀.up xs.up ε ⟨wt, a, ha⟩ s l H μ N₀ K 𝒢 sh s1
  have := aux_sym_10862.mul R (a := 3) (c := m₀)
  replace aux_sym_6135 := (Nat.dvd_factorial (by have := r1.pos; positivity) (aux_sym_10862.mul (ℱ (ℱ (ℱ R))) (a := 3 * m₀) (c := r))).trans aux_sym_6135
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, sh, aux_sym_4729.M.aux_lem_20038 s1, r1, r2, aux_sym_6438, aux_sym_6135, by omega, aux_sym_7098.trans aux_sym_4729.M.aux_le_lem_9066, fun g k => aux_sym_2206.aux_lem_17158 (aux_sym_9858 g k) (by omega), a7,
    fun p hp _ v => ?_⟩
  have n : (True ∧ (ℱ (ℱ R)) < p) ∧ ¬ p ∣ N₀ ∧ (ℱ (ℱ (ℱ (ℱ (ℱ (ℱ R)))))) < p := ⟨⟨trivial, by omega⟩, Nat.not_dvd_of_pos_of_lt aux_sym_6438 (by omega), by omega⟩
  replace h1 := aux_sym_4729.M.of_prime_lem_143 h1 hp.out v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, aux_sym_8248⟩ := h1.2 fun a ha => k a (aux_sym_1912 (aux_sym_4729.M.aux_le_lem_9066 (by omega) ha))
  refine ⟨_, s2, fun aux_sym_8218 => ?_⟩
  obtain ⟨j, A, e⟩ := s2.aux_sym_7902.2.2.1
  have g : CoprimeStruct (S.C D) 𝔱 o m x v K r m₀ δ := ⟨k, aux_sym_8218, ⟨(hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 ((d.mul_left _).trans aux_sym_6135)).symm,
    (hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 (((d.mul_left 3).mul_right _).trans aux_sym_6135)).symm⟩, s2, aux_sym_8248,
    h3 p hp.out n.1.2 v.V v.lt v.lt (fun a ha => k a (aux_sym_1912 (aux_sym_4729.M.aux_le_lem_9066 (by omega) ha))) δ ⟨s2.aux_sym_7902.1, s2.aux_sym_7902.2.1,
      ⟨j, of fun i i' => m₀ * A i i', e.trans (by ext; simp [mul_assoc])⟩, s2.aux_sym_7902.2.2.2⟩⟩
  obtain ⟨𝒜, F⟩ := h2 p n.2.1 v r m₀ δ g
  obtain ⟨Φ, G⟩ := h4 p n.2.2 v r m₀ δ g 𝒜 F
  exact ⟨𝒜, Φ, of_intermediate_field_complex_lem_5 F G⟩
end aux_sym_6671.AuxNs3532
