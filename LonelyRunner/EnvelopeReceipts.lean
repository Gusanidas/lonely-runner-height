module

public import LonelyRunner.EnvelopeNorm
public import LonelyRunner.EnvelopeData
public import LonelyRunner.SlabTable

@[expose] public section

namespace LonelyRunner

def slabHeightQ (j : ℕ) : ℚ := if j<6 then 1194600/10^6 else
  min (1194600/10^6) ((607255/10^6)*((j:ℚ)+1)/64*((slabHeight j:ℚ)/96))
def slabProductQ (j : ℕ) : ℚ := if j<6 then 340590/10^6 else
  min (340590/10^6) ((607255/10^6)*((j:ℚ)+1)/64*((slabArea j:ℚ)/96^2))
def leftThresholdQ (i : ℕ) : ℚ := (607255/10^6)*(i:ℚ)/2048
def radiusRatioQ (i : ℕ) := (slabHeightQ (i/32))^2/(slabProductQ (i/32)*leftThresholdQ i)
def receiptQ (i k : ℕ) : ℚ := (envelopeDigit i k:ℚ)/10^7

def roundedCoefficient (d₁ d₂ d₃ k : ℚ) : ℚ := d₁+(22097087/10^9)*d₂+(8963185/10^9)*d₃+(239971/10^9)*k

def matrixCertificate (i : ℕ) : Prop :=
  let r := radiusRatioQ i
  let v := receiptQ i
  kernelReceipt r (v 2) (v 1) (envelopeDigit i 0) ∧
  kernelReceipt (2048*r) (v 6) (v 5) (envelopeDigit i 4) ∧
  normReceipt r (171133064/10^10) (3204354/10^10) (v 2) (v 3) (v 8) ∧
  normReceipt (2048*r) (286716773/10^10) (8678663/10^10) (v 6) (v 7) (v 9) ∧
  normReceipt r (286716773/10^10) (8678663/10^10) (v 2) (v 3) (v 10)

def densityCertificate (i : ℕ) : Prop :=
  let v := receiptQ i
  let C := roundedCoefficient (v 8) (v 9) (v 10) (v 2)
  (1 ≤ v 11 ∨ (0 < leftThresholdQ i ∧ 0 < slabProductQ (i/32) ∧
    (slabProductQ (i/32))^11*C^22 ≤ (v 11)^40*(leftThresholdQ i)^11*(951664/10^6)^22))

instance (i : ℕ) : Decidable (matrixCertificate i) := by unfold matrixCertificate; infer_instance
instance (i : ℕ) : Decidable (densityCertificate i) := by unfold densityCertificate; infer_instance

private def cellOK (i : ℕ) : Bool := decide ((i=0 ∨ matrixCertificate i) ∧ densityCertificate i)
private def groupOK (b : ℕ) := (List.range 64).all (fun k => cellOK (b*64+k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group0 : groupOK 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group1 : groupOK 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group2 : groupOK 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group3 : groupOK 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group4 : groupOK 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group5 : groupOK 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group6 : groupOK 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group7 : groupOK 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group8 : groupOK 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group9 : groupOK 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group10 : groupOK 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group11 : groupOK 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group12 : groupOK 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group13 : groupOK 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group14 : groupOK 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group15 : groupOK 15=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group16 : groupOK 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group17 : groupOK 17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group18 : groupOK 18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group19 : groupOK 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group20 : groupOK 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group21 : groupOK 21=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group22 : groupOK 22=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group23 : groupOK 23=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group24 : groupOK 24=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group25 : groupOK 25=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group26 : groupOK 26=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group27 : groupOK 27=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group28 : groupOK 28=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group29 : groupOK 29=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group30 : groupOK 30=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group31 : groupOK 31=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem groups (i : Fin 32) : groupOK i.val=true := by
  fin_cases i
  · exact group0
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5
  · exact group6
  · exact group7
  · exact group8
  · exact group9
  · exact group10
  · exact group11
  · exact group12
  · exact group13
  · exact group14
  · exact group15
  · exact group16
  · exact group17
  · exact group18
  · exact group19
  · exact group20
  · exact group21
  · exact group22
  · exact group23
  · exact group24
  · exact group25
  · exact group26
  · exact group27
  · exact group28
  · exact group29
  · exact group30
  · exact group31

theorem envelope_certified {i : ℕ} (hi : i < 2048) : (i=0 ∨ matrixCertificate i) ∧ densityCertificate i := by
  let b : Fin 32 := ⟨i/64,by omega⟩
  have H := List.all_eq_true.mp (groups b) (i%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : b.val*64+i%64=i := by dsimp [b]; omega
  change cellOK (b.val*64+i%64)=true at H
  exact of_decide_eq_true (he ▸ H : cellOK i=true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem envelope_digit_mass : ((List.range 2048).map (fun i => envelopeDigit i 11)).sum = 4943761247 := by decide +kernel

theorem envelope_mass_comparison : (607255:ℚ)/10^6*(4943761247/(10^7*2048)) < 146589/10^6 := by decide +kernel

end LonelyRunner
